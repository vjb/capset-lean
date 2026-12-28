# Proof

What this project claims, the evidence, and how to check it yourself. Files in `results/` are raw output, saved as
they came out. The first line of each gives the date, the command and the exact commit.

| Claim | Evidence | Check it yourself |
|---|---|---|
| The search reaches 2, 4, 9 and 20 points in dimensions 1 to 4, and stops at 42 and 96 in dimensions 5 and 6 | [`compare-2000.jsonl`](../results/compare-2000.jsonl), 28 December 2026, one line per run with the points and the program | `python -m capset summary results/compare-2000.jsonl` prints the README table. To run it again: `python -m capset compare --out out/again.jsonl` (about 4 minutes) |
| Every method had the same number of builds | The `builds` field of each run; `test_every_method_spends_the_whole_budget` | Read the file, or run the tests |
| Evolved programs did no better than random ones, and ten times more tries didn't help | `compare-2000.jsonl` and [`compare-20000.jsonl`](../results/compare-20000.jsonl) (dimensions 5 and 6, 3 seeds) | `python -m capset summary results/compare-20000.jsonl` |
| Saved sets are valid and really come from their programs | `test_saved_sets_pass_the_checker_and_rebuild_from_their_programs` | `python -m unittest` |
| The checker catches a hidden line, a duplicate point, a wrong dimension and a false size | [`tests/test_checker.py`](../tests/test_checker.py), which also compares it with a separate list of lines on all 512 subsets of the plane | `python -m unittest tests.test_checker` |
| The checker shares no code with the search | `test_checker_imports_only_the_standard_library` | Read [`checker/check.py`](../checker/check.py) |
| A rejected set never comes out, and the search carries on | `test_a_broken_builder_is_caught_and_the_search_goes_on`, which uses a deliberately faulty builder | `python -m unittest tests.test_search` |
| Candidate programs can't run Python or work without limit | [`tests/test_language.py`](../tests/test_language.py) | `python -m unittest tests.test_language` |
| Lean's check says yes exactly when the points are a cap set of that size | `check_iff` in [`Basic.lean`](../lean/CapSet/Basic.lean), against the definitions `IsLine` and `IsCapSet` at the top of the file | `cd lean && lake build` |
| Lean accepts the best evolved set in each dimension and the published 112-point set | [`lean-4.34.1.txt`](../results/lean-4.34.1.txt), 28 December 2026 | `cd lean && lake build` |
| Nothing larger than 2, 4, 9 or 20 points exists in dimensions 1 to 4 | `maximum_1` to `maximum_4` at the end of [`Maximum.lean`](../lean/CapSet/Maximum.lean). `IsMaximum` says both that a set of that size exists and that no cap set is larger. Lean's output: the last entry of [`lean-4.34.1-maximum.txt`](../results/lean-4.34.1-maximum.txt), 28 December 2026 | `cd lean && lake build`, or `python -m unittest tests.test_lean`, which also checks that a wrong maximum is refused |
| Lean refuses the broken examples | The first four entries of the same file; [`Broken.lean`](../lean/CapSet/Broken.lean) proves three of them are not cap sets | `python -m unittest tests.test_lean` |

## What the Lean proofs rest on

Lean 4.34.1 (commit 5045d0056413), with no outside libraries. Every accepted proof uses the same three axioms, all
standard in Lean: `propext`, `Classical.choice` and `Quot.sound`. The proofs use `decide +kernel`, so Lean's kernel
does the computing. They don't use `native_decide`, which would also trust the compiler. In the saved output the
refused examples list a fourth axiom, `sorryAx`: that is how Lean marks a proof that failed.

## Known best sizes

2, 4, 9, 20, 45 and 112 for dimensions 1 to 6 are published results. This project proves the first four in Lean, and
takes 45 and 112 from the papers.

- All six are in Table 1 of Follett et al., [Partitions of AG(4,3) into maximal caps](https://arxiv.org/abs/1302.4703),
  and in [OEIS A090245](https://oeis.org/A090245).
- The counting argument used in `Maximum.lean` for dimensions 3 and 4: Davis and Maclagan, [The Card Game
  SET](https://doi.org/10.1007/BF02984846), *The Mathematical Intelligencer* 25, 2003.
- Dimension 4: Pellegrino, *Matematiche* 25, 1970. Dimension 5: Edel, Ferret, Landjev and Storme,
  *J. Combinatorial Theory A* 99, 2002.
- Dimension 6: Potechin, [Maximal caps in AG(6,3)](https://doi.org/10.1007/s10623-007-9132-z), *Designs, Codes and
  Cryptography* 46, 2008.

The 112-point set is the set A1 in Lemma 2.14 of Tyrrell, [arXiv:2209.10045](https://arxiv.org/abs/2209.10045). It is
rebuilt from that description in [`capset/published.py`](../capset/published.py).

## Not shown

The language-model proposer has never been run against a real model. Its tests use a stand-in client, so they cover
this project's handling of the text and nothing else.
