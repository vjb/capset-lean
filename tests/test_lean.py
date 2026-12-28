"""Lean accepts the saved proofs and refuses broken ones. Needs Lean; skipped without it."""

import json
import re
import shutil
import tempfile
import unittest
from pathlib import Path

from capset import KNOWN_BEST
from capset.prove import BROKEN, LEAN_DIR, MAXIMUM, code, lean_source, proof_files, run_lean
from capset.published import cap_112
from checker.check import find_fault

ROOT = Path(__file__).resolve().parent.parent
# Lean's three standard axioms. Anything else (sorryAx, or trust in the compiler) is a failure.
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


class ProofFiles(unittest.TestCase):
    """These need no Lean."""

    def test_no_shortcuts_in_any_lean_file(self) -> None:
        for path in (LEAN_DIR / "CapSet").rglob("*.lean"):
            source = path.read_text(encoding="utf-8")
            for word in ("sorry", "native_decide", "axiom ", "unsafe", "implemented_by", "extern"):
                self.assertNotIn(word, source, path.name)

    def test_each_proof_is_about_a_set_the_search_found(self) -> None:
        found = set()
        for path in (ROOT / "results").glob("compare-*.jsonl"):
            for line in path.read_text(encoding="utf-8").splitlines()[1:]:
                run = json.loads(line)
                if run["program"]:
                    found.add(lean_source(run["n"], run["size"], run["points"]))
        proofs = [p for p in proof_files() if p.parent.name == "Results"]
        self.assertEqual([p.stem for p in proofs], ["N1", "N2", "N3", "N4", "N5", "N6"])
        for path in proofs:
            self.assertIn(path.read_text(encoding="utf-8"), found, path.name)

    def test_the_proved_maximums_are_the_known_best_sizes(self) -> None:
        source = MAXIMUM.read_text(encoding="utf-8")
        stated = {int(n): int(m) for n, m in re.findall(r"IsMaximum (\d) (\d+) :=", source)}
        self.assertEqual(stated, {n: KNOWN_BEST[n] for n in range(1, 5)})

    def test_published_set_is_valid_and_labelled(self) -> None:
        self.assertIsNone(find_fault({"n": 6, "size": 112, "points": cap_112()}))
        source = (LEAN_DIR / "CapSet" / "Published" / "N6.lean").read_text(encoding="utf-8")
        self.assertIn("NOT found by the search", source)

    def test_code_puts_the_first_coordinate_lowest(self) -> None:
        self.assertEqual([code(p) for p in ("00", "10", "01", "22")], [0, 1, 3, 8])


@unittest.skipUnless(shutil.which("lake"), "Lean is not installed")
class LeanRuns(unittest.TestCase):
    def lean(self, n: int, size: int, pts: list[str]) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Claim.lean"
            path.write_text(lean_source(n, size, pts), encoding="utf-8")
            return run_lean(path)

    def test_accepts_a_real_cap_set(self) -> None:
        accepted, output = self.lean(2, 4, ["00", "01", "10", "11"])
        self.assertTrue(accepted, output)

    def test_refuses_broken_examples(self) -> None:
        for name, (n, size, pts) in BROKEN.items():
            with self.subTest(name):
                accepted, output = self.lean(n, size, pts)
                self.assertFalse(accepted)
                self.assertIn("decide", output)
                self.assertIn("false", output)

    def test_saved_proofs_use_only_standard_axioms(self) -> None:
        for path in proof_files():
            with self.subTest(path.name):
                accepted, output = run_lean(path)
                self.assertTrue(accepted, output)
                listed = re.search(r"depends on axioms: \[(.*?)\]", output, re.S)
                assert listed is not None, output
                self.assertLessEqual({a.strip() for a in listed[1].split(",")}, STANDARD)

    def test_no_larger_set_is_proved_for_dimensions_1_to_4(self) -> None:
        accepted, output = run_lean(MAXIMUM)
        self.assertTrue(accepted, output)
        listed = dict(re.findall(r"'CapSet\.(\w+)' depends on axioms: \[(.*?)\]", output, re.S))
        self.assertEqual(sorted(listed), [f"maximum_{n}" for n in range(1, 5)])
        for name, axioms in listed.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, STANDARD, name)

    def test_a_wrong_maximum_is_refused(self) -> None:
        source = MAXIMUM.read_text(encoding="utf-8")
        for right, wrong in (("4 20", "4 19"), ("3 9", "3 10")):
            with self.subTest(wrong), tempfile.TemporaryDirectory() as folder:
                self.assertIn(f"IsMaximum {right} :=", source)
                path = Path(folder) / "Wrong.lean"
                changed = source.replace(f"IsMaximum {right} :=", f"IsMaximum {wrong} :=")
                path.write_text(changed, encoding="utf-8")
                accepted, output = run_lean(path)
                self.assertFalse(accepted)
                self.assertIn("mismatch", output)


if __name__ == "__main__":
    unittest.main()
