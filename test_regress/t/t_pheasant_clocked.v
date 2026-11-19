// DESCRIPTION: Verilator: Pheasant activity gating of clocked logic
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  int cyc = 0;
  logic [63:0] crc = 64'h5aef0c8d_d70a4497;
  logic [63:0] sum = 0;

  // Inputs changing rarely
  logic [7:0] s1 = 0;
  logic [15:0] s2 = 0;

  // Clocked logic of rarely changing inputs, mostly skipped
  logic [15:0] r1 = 0;
  always @(posedge clk) r1 <= ({s1, s1} * 16'd3 + s2) ^ (s2 >> 2) * 16'd5 + {s2[7:0], s1} * 16'd7;

  // Feedback: a register reading itself
  logic [15:0] acc = 0;
  always @(posedge clk) acc <= acc + {8'b0, s1} * 16'd3 + (acc >> 3) * 16'd5 + 16'(s2[3:0]);

  // Conditional hold
  logic [15:0] hold = 0;
  always @(posedge clk) if (s2[0]) hold <= r1 * 16'd9 + (r1 >> 4) * 16'd11 + {s1, s1};

  // Memory written by element (shared flag scheme), read by combinational logic
  logic [7:0] mem[16];
  initial for (int i = 0; i < 16; ++i) mem[i] = 8'(i * 3);
  always @(posedge clk) if (s1[0]) mem[s2[3:0]] <= s1 * 8'd5 + s2[15:8] * 8'd3;
  wire [7:0] memrd = mem[s1[3:0]] + mem[s2[7:4]];

  // Two bodies writing parts of one variable: not the sole writers, so not gated
  logic [15:0] split = 0;
  always @(posedge clk) split[7:0] <= s1 * 8'd3 + s2[7:0] * 8'd5 + s1 * s2[15:8];
  always @(posedge clk) split[15:8] <= s2[7:0] * 8'd7 + s1 * 8'd9 + s2[15:8] * s1;

  // Reads time, so not gated
  logic [15:0] tlast = 0;
  always @(posedge clk) tlast <= 16'($time) * 16'd3 + {8'b0, s1} * 16'd5 + s2 * 16'd7;

  // Blocking temporary of clocked logic, read by combinational logic
  logic [15:0] tmp = 0;
  logic [15:0] r4 = 0;
  always @(posedge clk) begin
    tmp = (s2 ^ {s1, s1}) * 16'd13 + (s2 >> 1) * 16'd3;
    r4 <= tmp + 16'd1;
  end
  wire [15:0] tmpx = tmp * 16'd5 + (tmp >> 2) * 16'd7 + {s1, 8'd1} * tmp;

  // Clocked logic on a derived clock, reading logic of the main clock
  logic dclk = 0;
  always @(posedge clk) dclk = ~dclk;
  logic [15:0] dreg = 0;
  always @(posedge dclk) dreg <= dreg + r1 * 16'd3 + (hold >> 1) * 16'd5;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc[2:0] == 0) s1 <= crc[7:0];
    if (cyc[4:0] == 0) s2 <= crc[23:8];
    sum <= {sum[62:0], sum[63]} ^ {r1, acc, hold, memrd, split[7:0]}
           ^ {split[15:8], tlast, r4, tmpx, dreg[7:0]};
    if (cyc == 99) begin
      $write("sum=%x\n", sum);
      if (sum !== 64'haf297076_997d77f8) $stop;
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
