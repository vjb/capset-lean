---
name: prove-point-set
description: Prove a new cap-set point list in Lean 4 and record it without breaking provenance tests. Use when adding a published or constructed cap set, regenerating Lean proofs from a new search comparison, or checking why Lean rejected a candidate set.
---

# Prove and Record a Point Set in Lean 4

Work from the repository root. Points in $F_3^n$ are length-`n` strings of `'0'`, `'1'`, `'2'`.

## 1. Choose the right path (`Results/` vs `Published/`)

`tests/test_lean.py` (`test_each_proof_is_about_a_set_the_search_found`) enforces a strict split:
- **Found by this search (`lean/CapSet/Results/N1.lean` .. `N6.lean`):** never edit `Results/` or `results/` by hand. Run a comparison and regenerate:
  ```sh
  python -m capset compare --out results/compare-<budget>.jsonl --budget <budget>
  python -m capset proofs results/compare-<budget>.jsonl
  ```
- **Constructed or from a paper (`lean/CapSet/Published/<Name>.lean`):** never place external sets in `Results/`. Keep `NOT found by the search.` in the `origin` string (`test_published_set_is_valid_and_labelled`).

## 2. Check the point set independently first

Write a temporary JSON claim `{"n": <n>, "size": <k>, "points": ["00...", ...]}` and run the standalone checker (`checker/check.py`, which shares no code with `capset`):

```sh
python -m checker.check out/claim.json
```

Expect `OK: <k> points in dimension <n>, no three on a line`.

## 3. Generate the Lean proof file (never hand-write point codes)

1. Add the construction or loader (returning `list[str]`) in `capset/published.py` and register `LEAN_DIR / "CapSet" / "Published" / "<Name>.lean"` in `write_proofs()` in `capset/prove.py`, calling:
   ```python
   lean_source(n, len(pts), pts, f"NOT found by the search. Published: { citation }.")
   ```
   `lean_source` sorts points by `code(p)` (`sum(int(d) * 3**i)` — coordinate `0` is `3^0`, required by `increasing` in `Basic.lean`) and emits `isCapSet_of_check (by decide +kernel)` plus `#print axioms`.
2. Generate the `.lean` file and add `import CapSet.Published.<Name>` to `lean/CapSet.lean`:
   ```sh
   python -m capset proofs results/compare-2000.jsonl
   ```

## 4. Pitfalls from `LESSONS.md` and `tests/test_lean.py`

- **Name collisions in `CapSet.lean`:** `lean_source` emits `def points_<n>_<size>` and `theorem capSet_<n>_<size>` in `namespace CapSet`. Two files with the same `(n, size)` cannot both be imported in `lean/CapSet.lean` unless `lean_source` is given a disambiguating name suffix.
- **Forbidden tokens:** `test_no_shortcuts_in_any_lean_file` rejects any `.lean` file containing `sorry`, `native_decide`, `axiom `, `unsafe`, `implemented_by`, or `extern` — even inside comments!
- **Kernel bitmask check:** always prove via `isCapSet_of_check (by decide +kernel)`, which uses `mask` (`2^c ||| ...`) in `lean/CapSet/Basic.lean` for single-step bit lookups. List-scanning pairs timed out past 5 minutes in dimension 6 (`LESSONS.md`).
- **Upper-bound claims:** `Maximum.lean` proves optimality only for `n = 1..4`. Never claim Lean proved a maximum in dimensions `5` or `6`.

## 5. Verify

```sh
cd lean && lake build && cd ..
python -m unittest tests.test_lean -v
ruff check . && ruff format --check . && mypy
```

Confirm `#print axioms` lists only `[propext, Classical.choice, Quot.sound]` and all unit tests pass.
