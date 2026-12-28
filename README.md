# capset-lean

Small programs search for large cap sets, a separate checker tries to break each result, and Lean 4, a math proof checker, proves the winner is valid.

A cap set is a collection of points with no three on a line. The points live on a grid with only three positions in
each direction, 0, 1 and 2, where walking off one side brings you back on the other. In two dimensions the largest
cap set has 4 points, for example `00 01 10 11`. Adding `20` would break it, because `00 10 20` is a line. In four
dimensions the largest has 20 points out of 81, and beyond six dimensions the answer is not known.

## Try it

You need Python 3.10 or newer and nothing else.

```sh
git clone https://github.com/vjb/capset-lean.git
cd capset-lean
python -m capset find --n 4
```

It took about a second on a laptop. You should see the best set grow to 16, 18 and then 20 points, the known best for four dimensions, with the checker's verdict each time. Coordinate numbers inside the printed program wrap around the dimension (so `(x 5)` reads coordinate 1 in four dimensions), and the result is saved in `out/cap_4.json`.

With [Lean](https://lean-lang.org/install/) installed, add `--prove` to finish with a proof; Lean prints the three standard math axioms the proof depends on before the final verdict. The first time, Lean downloads the version this project uses.

## How it works

```mermaid
flowchart TD
    P["Propose<br/>write a small scoring program"] --> B["Build<br/>take points from highest score down"]
    B --> C{"Try to break<br/>separate checker looks for a line"}
    C -- "holds" --> L{"Prove in Lean<br/>kernel checks the proof"}
    L -- "accepted" --> W(["Valid cap set"])
    C -. "rejected" .-> P
    L -. "rejected" .-> P
```

The search doesn't pick points directly. It writes a short program that gives every point a score, then a simple
builder takes points from the highest score down, skipping any that would complete a line. Good programs are changed
and mixed to make new ones. Here is one that builds 20 points in four dimensions:

    (mod3 (sum (eq here (x 1))))

Those programs are treated as untrusted. They are written in a tiny language with no loops, files or outside calls,
and this project reads and runs them itself instead of handing them to Python.

A set that would be a new best goes to the checker, which shares no code with the search and tests every group of
three points. Once a set reaches the known best size, `--prove` sends it to Lean as well, and a rejection from either
one sends the search back to proposing. Lean also holds a proof that its own check matches the mathematical definition
of a cap set, so the final "yes" rests on Lean's small core and not on this project's Python.

### How far it gets

Each method built 2,000 sets with each of 10 random seeds. The table shows the largest set found, with the median over
the seeds in brackets.

| Dimension | Known best | Random order | Greedy | Random programs | Evolved programs |
|---|---|---|---|---|---|
| 1 | 2 | 2 (2) | 2 (2) | 2 (2) | 2 (2) |
| 2 | 4 | 4 (4) | 4 (4) | 4 (4) | 4 (4) |
| 3 | 9 | 9 (9) | 9 (9) | 9 (9) | 9 (9) |
| 4 | 20 | 20 (20) | 20 (20) | 20 (20) | 20 (20) |
| 5 | 45 | 39 (39) | 40 (40) | 42 (42) | 42 (42) |
| 6 | 112 | 77 (77) | 87 (86) | 96 (96) | 96 (96) |

The search matches the known best up to dimension 4 and falls short in dimensions 5 and 6. Searching over programs
beats picking points directly. Evolving the programs didn't beat writing them at random, and ten times more tries
didn't help either method.

Lean has proved the best evolved set in every dimension. It has also proved a 112-point set in dimension 6 that comes
from a published paper. The search did not find that one.

## What's real and what's simulated

The searches, the checks and the Lean proofs are all real runs, and their raw output is in [`results/`](results). A
language model can also write the programs, but that part has never been run: its tests use a stand-in, and none of
the results come from it.

## Tests

```sh
python -m unittest
```

The tests that run Lean are skipped if Lean isn't installed.

## Limits

- Lean proves that each set is valid. It does not prove that no larger one exists; the known best sizes come from
  published papers.
- Nothing here is a new discovery.
- The program language is small, and the search seems stuck at 42 points in dimension 5 and 96 in dimension 6.

## More

[Proof of each claim](docs/PROOF.md) · [Lessons learned](LESSONS.md) · [Working on the code](AGENTS.md)

## Credits and licence

The method, evolving a scoring program for a greedy builder and checking what it builds, follows FunSearch:
Romera-Paredes et al., [Mathematical discoveries from program search with large language
models](https://www.nature.com/articles/s41586-023-06924-6), *Nature* 625, 2023. This is a small independent version
and uses none of its code. The 112-point set is from Fred Tyrrell, [New lower bounds for cap
sets](https://arxiv.org/abs/2209.10045), 2023, which credits Calderbank and Fishburn, and Edel.

MIT licence, see [LICENSE](LICENSE).
