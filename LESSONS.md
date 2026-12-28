# Lessons

**Compare with the dumb version of your own idea.** Evolved programs beat greedy search easily, which looked like a
win for evolution. Writing programs at random, with no evolution, reached the same 42 and 96 points, and ten times more
tries changed nothing. The gain comes from searching over programs, not from evolving them. See
[`results/compare-2000.jsonl`](results/compare-2000.jsonl) and
[`results/compare-20000.jsonl`](results/compare-20000.jsonl).

**A check that is right can still be too expensive to prove with.** The first Lean check searched the whole list of
points for every pair. It worked up to dimension 5, then the build in dimension 6 was stopped on GitHub after more than
five minutes. Storing the set as one large number makes each look-up a single step, and the same proof now takes about
two seconds. The proof that the check is right was redone for the new version
([5eb6ac8](https://github.com/vjb/capset-lean/commit/5eb6ac8a9b91ba2194f7879034cf2d6b9953e83c)).

**Test what one part writes against what the next part reads.** The code that limits how deeply a program may nest and
the code that reads programs counted levels differently, so a mutated program could pass one and be refused by the
other. Running thousands of random changes through both found it at once. That test is
`test_mutations_always_stay_inside_the_language` in [`tests/test_language.py`](tests/test_language.py).

**Let the maths do the work before the computer does.** Trying every set of 21 points in dimension 4 is hopeless. A
counting argument from a 2003 paper needs only a few small checks, none over more than a few thousand cases, and Lean
accepts the whole file in about six seconds. A second short argument turned the count of triples into four counts of
pairs, so Lean never has to list triples at all. See [`Maximum.lean`](lean/CapSet/Maximum.lean).
