# Working on this project

The project searches for cap sets (points in F_3^n with no three on a line), checks each result with separate
code, and proves the result valid in Lean 4.

| Folder | What is there |
|---|---|
| `capset/language.py` | The small language candidate programs are written in: parser, limits, interpreter |
| `capset/space.py` | Points, and the builders that turn an order or a score into a cap set |
| `capset/proposers.py` | What writes new programs: random, mutation, and a language model (never run) |
| `capset/search.py`, `baselines.py` | The search loop, and the simpler searches it is compared with |
| `capset/prove.py` | Writes Lean files and runs Lean on them |
| `capset/published.py` | A published 112-point set for dimension 6, not found here |
| `capset/experiment.py` | Runs the comparison and saves raw results |
| `checker/check.py` | The independent checker |
| `lean/CapSet/Basic.lean` | The definition, the Lean check, and the proof that the check is right |
| `lean/CapSet/Maximum.lean` | The proof that nothing larger exists in dimensions 1 to 4, written by hand |
| `lean/CapSet/Results/` | One generated proof per dimension |
| `results/` | Raw output of real runs |
| `.claude/skills/prove-point-set/SKILL.md` | Procedure for proving and recording a new point set in Lean 4 |

## Commands

    python -m unittest                      # all tests; the Lean ones are skipped without Lean
    python -m capset find --n 4 --prove     # one search, ending in a Lean proof
    cd lean && lake build                   # every proof
    ruff check . && ruff format --check . && mypy

Python 3.10 or newer, no packages needed. Lean's version is pinned in `lean/lean-toolchain`.

## Rules

- Candidate programs are untrusted text. Never pass one to `eval`, `exec`, `import` or a shell. Every limit in
  `language.py` stays.
- `checker/check.py` imports nothing from `capset`, and `capset` never relaxes what it says.
- No `sorry`, `native_decide` or added axioms in `lean/`. The proofs must rest on Lean's kernel.
- Never hand-edit files in `results/` or `lean/CapSet/Results/`. Make new ones with the commands above. A new
  comparison goes in a new file, run from committed code.
- The table in the README is the output of `python -m capset summary results/compare-2000.jsonl`. A test compares them.
- The project proves that each set is valid, and that nothing larger exists in dimensions 1 to 4. Don't write that it
  proves the maximum in dimensions 5 or 6, or that it found anything new.

## Making a change

Add a test that fails without the change, run the commands above, and update `docs/PROOF.md` if a claim changed. When adding or regenerating a Lean point-set proof, follow [`.claude/skills/prove-point-set/SKILL.md`](.claude/skills/prove-point-set/SKILL.md).
