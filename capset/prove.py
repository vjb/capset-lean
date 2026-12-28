"""Turn a cap set into a Lean file and ask Lean whether the proof holds."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from .published import SOURCE, cap_112
from .record import provenance

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"

# Deliberately false claims (dimension, size, points). Lean must refuse every one.
BROKEN: dict[str, tuple[int, int, list[str]]] = {
    "hidden line": (2, 4, ["00", "10", "20", "11"]),
    "duplicate point": (2, 5, ["00", "01", "10", "11", "00"]),
    "false size": (2, 5, ["00", "01", "10", "11"]),
    "wrong dimension": (1, 4, ["00", "01", "10", "11"]),
}


def code(point: str) -> int:
    """The number Lean uses for a point: coordinate i is the digit of 3^i."""
    return sum(int(digit) * 3**i for i, digit in enumerate(point))


def lean_source(n: int, size: int, pts: list[str], origin: str = "Found by the search.") -> str:
    """A Lean file claiming that `pts` is a cap set of `size` points. It may be false."""
    ordered = sorted(pts, key=code)
    name = f"capSet_{n}_{size}"
    rows = "".join("  " + " ".join(ordered[i : i + 12]) + "\n" for i in range(0, len(ordered), 12))
    numbers = ", ".join(str(code(p)) for p in ordered)
    lines = re.sub(r"(.{1,92})(?: |$)", r"  \1\n", numbers).rstrip()
    return (
        "import CapSet.Basic\n\n"
        f"/-! Written by capset/prove.py. {size} points in dimension {n}.\n"
        f"{origin}\n\n{rows}-/\n\n"
        "namespace CapSet\n\n"
        f"def points_{n}_{size} : List Nat := [\n{lines}]\n\n"
        f"theorem {name} : IsCapSet (points_{n}_{size}.map (point {n})) {size} :=\n"
        "  isCapSet_of_check (by decide +kernel)\n\n"
        f"#print axioms {name}\n\n"
        "end CapSet\n"
    )


def run_lean(source: Path) -> tuple[bool, str]:
    """Check one file with the pinned Lean. Returns whether it was accepted, and Lean's output."""
    if shutil.which("lake") is None:
        raise RuntimeError("Lean is not installed; see https://lean-lang.org/install/")
    imports = re.findall(r"^import (\S+)", source.read_text(encoding="utf-8"), re.M)
    subprocess.run(["lake", "build", *imports], cwd=LEAN_DIR, check=True, capture_output=True)
    done = subprocess.run(
        ["lake", "env", "lean", str(source.resolve())],
        cwd=LEAN_DIR, capture_output=True, text=True, encoding="utf-8",
    )  # fmt: skip
    return done.returncode == 0, (done.stdout + done.stderr).strip()


def lean_accepts(n: int, pts: list[str], source: Path) -> str | None:
    """Write the proof to `source` and check it. Returns Lean's complaint, or None if accepted."""
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text(lean_source(n, len(pts), pts), encoding="utf-8", newline="\n")
    accepted, output = run_lean(source)
    print(output)
    return None if accepted else f"Lean rejected the proof: {output}"


def write_proofs(results: Path) -> list[Path]:
    """Write one proof per dimension: the largest set evolved programs found, lowest seed first.

    The published set for dimension 6 goes in its own folder, so the two are never confused.
    """
    best: dict[int, dict[str, object]] = {}
    for line in results.read_text(encoding="utf-8").splitlines()[1:]:
        run = json.loads(line)
        n = run["n"]
        if run["method"] == "evolved programs" and (
            n not in best or run["size"] > int(str(best[n]["size"]))
        ):
            best[n] = run
    files = {
        LEAN_DIR / "CapSet" / "Published" / "N6.lean": lean_source(
            6, 112, cap_112(), f"NOT found by the search. Published: {SOURCE}."
        )
    }
    for n, run in best.items():
        pts = [str(p) for p in run["points"]]  # type: ignore[attr-defined]
        files[LEAN_DIR / "CapSet" / "Results" / f"N{n}.lean"] = lean_source(n, len(pts), pts)
    for path, source in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding="utf-8", newline="\n")
    return sorted(files)


# Proves that nothing larger exists in dimensions 1 to 4. Written by hand, unlike the files below.
MAXIMUM = LEAN_DIR / "CapSet" / "Maximum.lean"


def proof_files() -> list[Path]:
    """The generated proofs, one set each."""
    return sorted((LEAN_DIR / "CapSet" / "Results").glob("*.lean")) + sorted(
        (LEAN_DIR / "CapSet" / "Published").glob("*.lean")
    )


def certify(out: Path) -> bool:
    """Run Lean on every proof and every broken example, and save exactly what it says."""
    version = subprocess.run(
        ["lean", "--version"], cwd=LEAN_DIR, check=True, capture_output=True, text=True
    ).stdout.strip()
    as_expected = True
    with out.open("x", encoding="utf-8", newline="\n") as f:

        def report(title: str, path: Path, expected: bool) -> None:
            nonlocal as_expected
            start = time.perf_counter()
            accepted, output = run_lean(path)
            as_expected &= accepted == expected
            verdict = "ACCEPTED" if accepted else "REFUSED"
            seconds = time.perf_counter() - start
            entry = f"== {title}: {verdict} in {seconds:.1f}s\n{output}\n\n"
            f.write(entry)
            print(entry, end="", flush=True)

        f.write(json.dumps({**provenance(), "lean": version}) + "\n\n")
        with tempfile.TemporaryDirectory() as folder:
            for name, (n, size, pts) in BROKEN.items():
                path = Path(folder) / f"{name.replace(' ', '_')}.lean"
                origin = f"DELIBERATELY BROKEN: {name}."
                path.write_text(lean_source(n, size, pts, origin), encoding="utf-8")
                report(f"broken example, {name}", path, expected=False)
        for path in [*proof_files(), MAXIMUM]:
            report(path.relative_to(LEAN_DIR).as_posix(), path, expected=True)
    return as_expected
