"""Candidate programs are untrusted: only the small language may run, within its limits."""

import random
import unittest

from capset.language import CLAMP, MAX_NODES, ProgramError, compile_program, node_count, parse, show
from capset.proposers import MutationProposer, Scored, random_program


def run(program: str, point: tuple[int, ...]) -> int:
    return compile_program(parse(program))(point)


class Meaning(unittest.TestCase):
    def test_each_operator(self) -> None:
        p = (2, 0, 1, 1)
        cases = {
            "7": 7, "(x 0)": 2, "(x 6)": 1, "(count 1)": 2, "(add 2 3)": 5, "(sub 2 3)": -1,
            "(mul 2 3)": 6, "(min 2 3)": 2, "(max 2 3)": 3, "(eq 2 2)": 1, "(eq 2 3)": 0,
            "(lt 2 3)": 1, "(lt 3 2)": 0, "(mod3 -1)": 2, "(if 1 5 6)": 5, "(if 0 5 6)": 6,
            "(sum here)": 4, "(sum pos)": 6, "(sum (mul here next))": 3,
        }  # fmt: skip
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(run(program, p), expected)


class Untrusted(unittest.TestCase):
    def test_everything_outside_the_language_is_refused(self) -> None:
        bad = [
            "", ")", "(", "()", "(add 1", "(add 1 2) 3", "(add 1)", "(add 1 2 3)", "100", "1.5",
            "here", "(sum (sum here))", "(x -1)", "(x here)", "((add) 1 2)", "(sum here",
            "__import__('os').system('echo hi')", "(open /etc/passwd)", "(exec 1)", "(eval 1)",
            "lambda: 0", "(x __class__)", "(1 2)",
        ]  # fmt: skip
        for program in bad:
            with self.subTest(program), self.assertRaises(ProgramError):
                parse(program)

    def test_huge_programs_are_refused(self) -> None:
        wide = "1"
        for _ in range(7):
            wide = f"(add {wide} {wide})"
        for program in (wide, "(mod3 " * 300 + "1" + ")" * 300, "(" * 1900, "1" * 5000):
            with self.subTest(program[:20]), self.assertRaises(ProgramError):
                parse(program)

    def test_numbers_cannot_explode(self) -> None:
        program = "99"
        for _ in range(9):
            program = f"(mul 99 {program})"
        self.assertEqual(run(program, (0,)), CLAMP)

    def test_mutations_always_stay_inside_the_language(self) -> None:
        rng = random.Random(0)
        proposer = MutationProposer(rng)
        parents = [Scored(show(random_program(rng)), 1) for _ in range(2)]
        for _ in range(3000):
            child = proposer.propose(parents)
            self.assertLessEqual(node_count(parse(child)), MAX_NODES)
            run(child, (0, 1, 2))
            parents = [Scored(child, 1), parents[0]]


if __name__ == "__main__":
    unittest.main()
