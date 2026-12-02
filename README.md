# Nonogram Solver

An original nonogram solver written from scratch for the make.fun
"Build the best nonogram solver, 2 December 2026" bounty.

## How it solves

- **Exact line solving.** Each row and column is solved exactly with a
  forward/backward dynamic program over its block placements: a cell is
  set only when every placement consistent with the known cells agrees
  on it. Lines are propagated to a fixed point with a dirty-line queue.
- **Probing.** At the root, every unknown cell is tried both ways with
  propagation only; a value that contradicts is ruled out, and cells both
  trials agree on are kept. Passes repeat until nothing moves.
- **Backtracking search.** When propagation and probing stall, the solver
  branches on the unknown cell of the most constrained line whose fill
  frequency (counting DP over placements) is closest to a half, most
  likely value first, with full backtracking.
- **Deterministic budgets.** All work is capped by counts (line solves,
  search nodes, probe trials) shared across the set — never by the wall
  clock — so two runs write byte-identical output. A puzzle whose budget
  runs out is still answered with its best propagated partial grid, so
  every instance is always answered in format.

## Run

`node main.ts` reads `/input/<id>/puzzle.txt` (`i001`–`i010`) and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty). Locally the input
and output directories can be set with `MAKEFUN_INPUT_DIR` and
`MAKEFUN_OUTPUT_DIR`. Node 22, no dependencies, no network.

## Practice score

600,000 / 1,000,000 on the kit practice set (6 of 10 puzzles solved;
the four 60–70-a-side puzzles are answered with partial grids).
Verified with the kit grader (`grade-local --driver process`): two
executions, 10.7 s and 11.0 s of the 60 s wall budget (18%), outputs
byte-identical across runs, all 10 instances answered in format, entry
26,213 bytes (limit 1 MiB). The same solver scores 600,000 on two
additional sets drawn with the kit generator from other seeds, each in
about 10 s.
