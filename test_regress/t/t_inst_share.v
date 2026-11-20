// DESCRIPTION: Verilator: Verilog Test module
//
// -finst-share: statements common to the instances of a module that is not
// inlined move into shared functions. Four instances of 'sub' (and two of a
// differently parameterized 'sub') run on different inputs; the top recomputes
// every instance with its own copy of the logic and compares each cycle.
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  localparam int N = 4;
  localparam int W = 100;

  integer cyc = 0;
  logic [31:0] seed[N+2];
  logic [63:0] sum[N+2];

  always_comb for (int k = 0; k < N + 2; ++k) seed[k] = 32'h9e3779b9 * (cyc + 1) ^ k;

  genvar g;
  for (g = 0; g < N; ++g) begin : gen
    sub #(.W(W)) u (.clk, .seed(seed[g]), .sum(sum[g]));
  end
  sub #(.W(70)) v0 (.clk, .seed(seed[N]), .sum(sum[N]));
  sub #(.W(70)) v1 (.clk, .seed(seed[N+1]), .sum(sum[N+1]));

  // Reference: the same equations, computed here for each instance
  logic [W-1:0] racc[N+2];
  logic [31:0] rcnt[N+2];
  logic [63:0] rsum[N+2];
  logic [W-1:0] rlfsr[N+2];
  logic [63:0] rmix[N+2];
  initial begin
    for (int k = 0; k < N + 2; ++k) begin
      racc[k] = '0;
      rcnt[k] = '0;
      rsum[k] = '0;
      rlfsr[k] = W'({4{32'hace12357}}) & (k < N ? {W{1'b1}} : {{(W - 70) {1'b0}}, {70{1'b1}}});
      rmix[k] = '0;
    end
  end
  always @(posedge clk) begin
    for (int k = 0; k < N + 2; ++k) begin
      automatic int w = k < N ? W : 70;
      automatic logic [W-1:0] mask = w == W ? {W{1'b1}} : {{(W - 70) {1'b0}}, {70{1'b1}}};
      automatic logic [W-1:0] t = W'({(W / 32 + 1) {seed[k] ^ rcnt[k]}});
      automatic logic [W-1:0] x;
      automatic logic [W-1:0] top;
      automatic logic [W-1:0] fb;
      automatic logic [W-1:0] ltop;
      automatic logic [W-1:0] y;
      t = t & mask;
      y = (rlfsr[k] ^ (rlfsr[k] >> 3) ^ (rlfsr[k] << 5)) & mask;
      y = (y + (y >> 11)) & mask;
      y = (y ^ (y >> 7) ^ (W'(rmix[k]) << 9)) & mask;
      y = (y + (y << 13) + (rlfsr[k] >> 2)) & mask;
      y = (y ^ (y >> 17) ^ (racc[k] << 1)) & mask;
      y = (y + (y >> 5) + W'(rmix[k])) & mask;
      x = (((t << 3) ^ (t >> 5)) & mask) ^ racc[k] ^ y;
      if (rcnt[k][0]) x = x + W'({t[31:0], t[63:32]});
      top = (racc[k] >> (w - 64)) & W'(64'hffffffffffffffff);
      rsum[k] <= rsum[k] ^ racc[k][63:0] ^ top[63:0] ^ rmix[k];
      fb = ((rlfsr[k] << 1) ^ (rlfsr[k][w-1] ? W'(64'h1b) : '0)) & mask;
      rlfsr[k] <= fb ^ (fb >> 7);
      ltop = (rlfsr[k] >> (w - 64)) & W'(64'hffffffffffffffff);
      rmix[k] <= {rmix[k][62:0], rmix[k][63]} + rlfsr[k][63:0] + ltop[63:0];
      racc[k] <= (racc[k] + x) & mask;
      rcnt[k] <= rcnt[k] + 1;
    end
  end

  int errors = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc > 0) begin
      for (int k = 0; k < N + 2; ++k) begin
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

module sub #(
    parameter int W = 100
) (
    input clk,
    input logic [31:0] seed,
    output logic [63:0] sum
);
  /*verilator no_inline_module*/

  logic [W-1:0] acc;
  logic [W-1:0] x;
  logic [31:0] cnt;
  // Internal state independent of the ports: identical code in every instance
  logic [W-1:0] lfsr;
  logic [63:0] mix;

  initial begin
    acc = '0;
    cnt = '0;
    sum = '0;
    lfsr = W'({4{32'hace12357}});
    mix = '0;
  end


  // Internal mixing (identical code in every instance) in the same block as
  // logic using the input port, so the functions differ per instance
  always_comb begin
    logic [W-1:0] t;  // Block temporaries: become function locals
    logic [W-1:0] y;
    y = lfsr ^ (lfsr >> 3) ^ (lfsr << 5);
    y = y + (y >> 11);
    y = y ^ (y >> 7) ^ (W'(mix) << 9);
    y = y + (y << 13) + (lfsr >> 2);
    y = y ^ (y >> 17) ^ (acc << 1);
    y = y + (y >> 5) + W'(mix);
    t = W'({(W / 32 + 1) {seed ^ cnt}});
    x = (t << 3) ^ (t >> 5) ^ acc ^ y;
    if (cnt[0]) x = x + W'({t[31:0], t[63:32]});
  end

  // One block: the port-independent part is the same code in every instance, the
  // write of the output port 'sum' refers to the parent's variable for this
  // instance, so the functions differ and only the common run can be shared
  always @(posedge clk) begin
    logic [W-1:0] fb;  // Block temporary: becomes a function local
    fb = (lfsr << 1) ^ (lfsr[W-1] ? W'(64'h1b) : '0);
    lfsr <= fb ^ (fb >> 7);
    mix <= {mix[62:0], mix[63]} + lfsr[63:0] + lfsr[W-1-:64];
    acc <= acc + x;
    cnt <= cnt + 1;
    sum <= sum ^ acc[63:0] ^ acc[W-1-:64] ^ mix;
  end

endmodule
