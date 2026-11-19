// DESCRIPTION: Verilator: Pheasant activity gating
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk,
    input clk2,
    input [31:0] in,
    output reg [31:0] y
);

  reg [31:0] a;
  always @(posedge clk) a <= in;
  // Skipping this while 'a' is unchanged would keep the value the other writer gave 'y'
  always @* y = ((a * 3) ^ (a >> 2)) + ((a << 5) | (a * 7)) - (a ^ 32'h5a5a5a5a);
  always @(posedge clk2) y = in;

endmodule
