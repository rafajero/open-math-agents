#!/usr/bin/env python3
"""Restore the pinned toolchain and compile only the requested Sumner modules."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import time
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / "toolchain-cache"
VERSION = "4.33.1"
DIST = f"lean-{VERSION}-linux"
LEAN = CACHE / DIST / "bin/lean"
MATHLIB = CACHE / "mathlib"
ASSET = f"https://github.com/leanprover/lean4/releases/download/v{VERSION}/{DIST}.tar.zst"
MATHLIB_TAG = f"https://codeload.github.com/leanprover-community/mathlib4/tar.gz/refs/tags/v{VERSION}"
SIZE = 570_405_234
SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
STEP = 6 * 1024**2


def release_url():
    headers = subprocess.check_output(["curl", "-fsSI", "--retry", "3", ASSET], text=True)
    return next(line.split(":", 1)[1].strip() for line in headers.splitlines()
                if line.lower().startswith("location:"))


def fetch_range(url, fd, start, stop):
    request = Request(url, headers={"Range": f"bytes={start}-{stop}"})
    expected = f"bytes {start}-{stop}/{SIZE}"
    try:
        with urlopen(request, timeout=25) as response:
            if response.status != 206 or response.headers.get("Content-Range") != expected:
                raise ValueError(f"Unexpected response for archive range {start}-{stop}")
            data = response.read()
        if len(data) != stop - start + 1:
            raise ValueError(f"Incomplete archive range {start}-{stop}")
        os.pwrite(fd, data, start)
    except Exception:
        if stop - start + 1 <= 512 * 1024:
            raise
        for part in range(start, stop + 1, 512 * 1024):
            for attempt in range(3):
                try:
                    fetch_range(url, fd, part, min(stop, part + 512 * 1024 - 1))
                    break
                except Exception:
                    if attempt == 2:
                        raise
                    time.sleep(1)


def restore_lean(stage):
    if LEAN.exists():
        print(subprocess.check_output([LEAN, "--version"], text=True).strip(), flush=True)
        return
    archive = stage / "lean.tar.zst"
    url = release_url()
    with archive.open("w+b") as dest:
        dest.truncate(SIZE)
        with ThreadPoolExecutor(20) as pool:
            jobs = [pool.submit(fetch_range, url, dest.fileno(), start, min(SIZE, start + STEP) - 1)
                    for start in range(0, SIZE, STEP)]
            for count, job in enumerate(as_completed(jobs), 1):
                job.result()
                if count % 10 == 0 or count == len(jobs):
                    print(f"Lean archive ranges {count}/{len(jobs)}", flush=True)
        if hashlib.file_digest(dest, "sha256").hexdigest() != SHA256:
            raise ValueError("Lean archive SHA-256 does not match the release digest")
    subprocess.run(["tar", "-I", "zstd", "-xf", archive, "-C", stage], check=True)
    binary = stage / DIST / "bin/lean"
    print(subprocess.check_output([binary, "--version"], text=True).strip(), flush=True)
    (stage / DIST).rename(CACHE / DIST)


def restore_mathlib(stage):
    expected = f"leanprover/lean4:v{VERSION}"
    if MATHLIB.exists():
        if (MATHLIB / "lean-toolchain").read_text().strip() != expected:
            raise ValueError(f"Unexpected Mathlib version in {MATHLIB}")
        return
    archive = stage / "mathlib.tar.gz"
    source = stage / "mathlib"
    source.mkdir()
    subprocess.run(["curl", "-fLsS", "--retry", "3", MATHLIB_TAG, "-o", archive], check=True)
    subprocess.run(["tar", "-xzf", archive, "--strip-components=1", "-C", source], check=True)
    if (source / "lean-toolchain").read_text().strip() != expected:
        raise ValueError("Mathlib tag does not use the selected Lean toolchain")
    source.rename(MATHLIB)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("targets", nargs="*", default=["R24283/CutSideClosure.lean",
                                                    "R24284/SingleCenterPacking.lean"])
    cli.add_argument("--toolchain-only", action="store_true", help="Skip Mathlib and the project build")
    args = cli.parse_args()
    CACHE.mkdir(exist_ok=True)
    if shutil.disk_usage(CACHE).free < (5 if not LEAN.exists() else 2) * 1024**3:
        cli.error("insufficient free space for the pinned toolchain and caches")
    with tempfile.TemporaryDirectory(prefix="restore284-", dir=CACHE) as tmp:
        stage = Path(tmp)
        if args.toolchain_only:
            restore_lean(stage)
            return
        with ThreadPoolExecutor(2) as pool:
            lean_job = pool.submit(restore_lean, stage)
            mathlib_job = pool.submit(restore_mathlib, stage)
            lean_job.result()
            mathlib_job.result()
    paths = CACHE / "paths"
    mathlib_build = MATHLIB / ".lake/build/lib/lean"
    if (not mathlib_build.is_dir() or not paths.is_file()
            or str(mathlib_build) not in paths.read_text().strip().split(os.pathsep)):
        Path("/tmp/tool277ok").touch()
        Path("/tmp/math277ok").touch()
        subprocess.run([sys.executable, "R24277/Infraestrutura/setup277.py"], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "R24277/Infraestrutura/build277.py", *args.targets], cwd=ROOT,
                   check=True)


if __name__ == "__main__":
    main()
