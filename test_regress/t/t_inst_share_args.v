// DESCRIPTION: Verilator: Verilog Test module
//
// -finst-share: a run of statements common to the instances computes more
// temporaries than a shared function may take by reference (MAX_ARGS), and a
// statement that differs per instance uses all of them. Sharing must stay
// within the limit. The top recomputes every instance and compares each cycle.
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  localparam int N = 4;

  integer cyc = 0;
  logic [63:0] seed[N];
  logic [63:0] sum[N];

  always_comb for (int k = 0; k < N; ++k) seed[k] = 64'h9e3779b97f4a7c15 * 64'(cyc + 1) ^ 64'(k);

  genvar g;
  for (g = 0; g < N; ++g) begin : gen
    sub u (.clk, .seed(seed[g]), .sum(sum[g]));
  end

  // Reference: the same equations, computed here for each instance
  logic [63:0] rlfsr[N];
  logic [63:0] rsum[N];
  initial begin
    for (int k = 0; k < N; ++k) begin
      rlfsr[k] = 64'hace12357_0badf00d;
      rsum[k] = '0;
    end
  end
  always @(posedge clk) begin
    for (int k = 0; k < N; ++k) begin
      automatic logic [63:0] t[12];
      automatic logic [63:0] x;
      t[0] = rlfsr[k] ^ (rlfsr[k] >> 3);
      for (int j = 1; j < 12; ++j) t[j] = (t[j-1] + (t[j-1] << (j + 1))) ^ (rlfsr[k] >> j);
      x = '0;
      for (int j = 0; j < 12; ++j) x = x ^ ((t[j] & seed[k]) + 64'(j));
      rsum[k] <= rsum[k] + x;
      rlfsr[k] <= {rlfsr[k][62:0], rlfsr[k][63] ^ rlfsr[k][62] ^ rlfsr[k][60] ^ rlfsr[k][59]};
    end
  end

  int errors = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc > 0) begin
      for (int k = 0; k < N; ++k) begin
        if (sum[k] !== rsum[k]) begin
          if (errors < 5) $display("%%Error: cyc=%0d inst %0d sum=%h exp=%h", cyc, k, sum[k], rsum[k]);
          errors <= errors + 1;
        end
      end
    end
    if (cyc == 200) begin
      if (errors != 0) $stop;
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule

module sub (
    input clk,
    input logic [63:0] seed,
    output logic [63:0] sum
);
  /*verilator no_inline_module*/

  logic [63:0] lfsr;

  initial begin
    lfsr = 64'hace12357_0badf00d;
    sum = '0;
  end

  always @(posedge clk) begin
    // Block temporaries: become function locals. Their computation is the same
    // code in every instance; the use of the input port 'seed' and the write of
    // the output port 'sum' refer to the parent's variables for this instance.
    logic [63:0] t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11;
    t0 = lfsr ^ (lfsr >> 3);
    t1 = (t0 + (t0 << 2)) ^ (lfsr >> 1);
    t2 = (t1 + (t1 << 3)) ^ (lfsr >> 2);
    t3 = (t2 + (t2 << 4)) ^ (lfsr >> 3);
    t4 = (t3 + (t3 << 5)) ^ (lfsr >> 4);
    t5 = (t4 + (t4 << 6)) ^ (lfsr >> 5);
    t6 = (t5 + (t5 << 7)) ^ (lfsr >> 6);
    t7 = (t6 + (t6 << 8)) ^ (lfsr >> 7);
    t8 = (t7 + (t7 << 9)) ^ (lfsr >> 8);
    t9 = (t8 + (t8 << 10)) ^ (lfsr >> 9);
    t10 = (t9 + (t9 << 11)) ^ (lfsr >> 10);
    t11 = (t10 + (t10 << 12)) ^ (lfsr >> 11);
    sum <= sum + (((t0 & seed) + 64'd0) ^ ((t1 & seed) + 64'd1) ^ ((t2 & seed) + 64'd2)
                  ^ ((t3 & seed) + 64'd3) ^ ((t4 & seed) + 64'd4) ^ ((t5 & seed) + 64'd5)
                  ^ ((t6 & seed) + 64'd6) ^ ((t7 & seed) + 64'd7) ^ ((t8 & seed) + 64'd8)
                  ^ ((t9 & seed) + 64'd9) ^ ((t10 & seed) + 64'd10) ^ ((t11 & seed) + 64'd11));
    lfsr <= {lfsr[62:0], lfsr[63] ^ lfsr[62] ^ lfsr[60] ^ lfsr[59]};
  end

endmodule
