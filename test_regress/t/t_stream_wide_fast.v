// DESCRIPTION: Verilator: Verilog Test module
//
// Left streaming of wide values ({<<S{x}} with x over 64 bits), checked against
// a bit-by-bit definition on random data. Power of 2 slice sizes up to 32 use
// VL_STREAML_FAST_WWI, including widths that leave a partial most-significant
// slice; S=6 and S=64 keep the generic VL_STREAML_WWI.
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  integer cyc = 0;
  logic [511:0] src;
  int errors[15];

  always @(posedge clk) begin
    for (int k = 0; k < 16; ++k) src[k*32+:32] <= $urandom;
    cyc <= cyc + 1;
    if (cyc == 500) begin
      automatic int total = 0;
      foreach (errors[k]) total += errors[k];
      if (total != 0) begin
        $display("%%Error: %0d mismatches", total);
        $stop;
      end
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Width, slice size
  chk #(65, 1) c0 (.clk, .cyc, .src, .errors(errors[0]));
  chk #(65, 2) c1 (.clk, .cyc, .src, .errors(errors[1]));
  chk #(70, 4) c2 (.clk, .cyc, .src, .errors(errors[2]));
  chk #(100, 8) c3 (.clk, .cyc, .src, .errors(errors[3]));
  chk #(127, 16) c4 (.clk, .cyc, .src, .errors(errors[4]));
  chk #(97, 32) c5 (.clk, .cyc, .src, .errors(errors[5]));
  chk #(96, 1) c6 (.clk, .cyc, .src, .errors(errors[6]));
  chk #(128, 8) c7 (.clk, .cyc, .src, .errors(errors[7]));
  chk #(256, 8) c8 (.clk, .cyc, .src, .errors(errors[8]));
  chk #(256, 32) c9 (.clk, .cyc, .src, .errors(errors[9]));
  chk #(301, 4) c10 (.clk, .cyc, .src, .errors(errors[10]));
  chk #(511, 1) c11 (.clk, .cyc, .src, .errors(errors[11]));
  chk #(512, 16) c12 (.clk, .cyc, .src, .errors(errors[12]));
  chk #(96, 6) c13 (.clk, .cyc, .src, .errors(errors[13]));
  chk #(130, 64) c14 (.clk, .cyc, .src, .errors(errors[14]));

endmodule

module chk #(
    parameter int W,
    parameter int S
) (
    input clk,
    input integer cyc,
    input logic [511:0] src,
    output int errors
);

  wire [W-1:0] in = src[W-1:0];
  wire [W-1:0] got = {<<S{in}};

  // Slices are taken from the LSB end; slice k (bits k*S upwards) lands at
  // W-S-k*S. A partial most-significant slice lands at bit 0.
  logic [W-1:0] exp;
  always_comb begin
    exp = '0;
    for (int i = 0; i < W; i += S) begin
      for (int b = 0; b < S && i + b < W; ++b) begin
        exp[(W - S - i > 0 ? W - S - i : 0) + b] = in[i + b];
      end
    end
  end

  initial errors = 0;
  always @(posedge clk) begin
    if (cyc > 1 && got !== exp) begin
      if (errors < 3) $display("%%Error: W=%0d S=%0d in=%h got=%h exp=%h", W, S, in, got, exp);
      errors <= errors + 1;
    end
  end

endmodule
