"""What produced a saved result: when, from which code, with which command."""

from __future__ import annotations

import platform
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


def _git(*args: str) -> str:
    here = Path(__file__).resolve().parent
    return subprocess.run(["git", *args], cwd=here, capture_output=True, text=True).stdout.strip()


def provenance() -> dict[str, object]:
    changed = _git("status", "--porcelain", "--", ".", "../checker", "../lean")
    return {
        "started": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "command": "python -m capset " + " ".join(sys.argv[1:]),
        "commit": _git("rev-parse", "HEAD"),
        "uncommitted_code": changed != "",
        "python": platform.python_version(),
    }
