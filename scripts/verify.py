#!/usr/bin/env python3
"""Check the frozen sources, build with Lake, and check the two query lists."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/build/lib/lean"
LOG = ROOT / ".lake/verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
QUERIES = {"EASD/Audit.lean": 2026, "Joint/Full436.lean": 76}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def sources():
    expected = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        expected[name] = digest
    paths = [ROOT / "EAS.lean"]
    for folder in ("EAS", "EASD", "Joint"):
        paths.extend((ROOT / folder).rglob("*.lean"))
    names = {p.relative_to(ROOT).as_posix() for p in paths}
    configs = {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}
    check(len(names) == 951 and names | configs == set(expected),
          "Unexpected source list. Compare the checkout with SHA256SUMS.")
    for name, digest in expected.items():
        check(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest,
              "SHA-256 mismatch in " + name)
    print("Verified 951 Lean files and 3 build inputs.", flush=True)
    return names


def audit(source, result):
    queries = re.findall(r"^#print axioms\s+(\S+)", (ROOT / source).read_text(encoding="utf-8"), re.M)
    check(len(set(queries)) == len(queries) == QUERIES[source], "Unexpected query list")
    check("sorryAx" not in result and "declaration uses" not in result,
          "Untrusted diagnostic in " + source)
    reports = re.findall(
        r"'(\S+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result)
    seen = Counter(name for name, _ in reports)
    check(seen == Counter(queries),
          f"{source} unmatched reports: {Counter(queries) - seen}, extra: {seen - Counter(queries)}")
    for name, body in reports:
        extra = {s.strip() for s in body.split(",") if s.strip()} - ALLOWED
        check(not extra, f"{name} uses unexpected axioms {extra}")
    print(f"{source} passed {len(queries)} axiom checks.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="offline integrity check")
    args = parser.parse_args()
    names = sources()
    if args.sources_only:
        return
    LOG.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT, encoding="utf-8")
    print(version, flush=True)
    check("version 4.36.0," in version, "Expected Lean 4.36.0")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    sources()
    for name in sorted(names):
        rel = name[6:] if name.startswith("Joint/") else name
        artifact = (OUT / rel).with_suffix(".olean")
        check(artifact.is_file() and artifact.stat().st_size, f"Missing output {artifact}")
    print("Found all 951 compiled modules.", flush=True)
    for name in QUERIES:
        cmd = ["lake", "env", "lean"]
        cmd += ["-R", "Joint"] if name.startswith("Joint/") else ["-DwarningAsError=true"]
        log = LOG / (Path(name).stem + ".log")
        print(f"Checking {name}, see {log}", flush=True)
        with log.open("w", encoding="utf-8") as out:
            subprocess.run(cmd + [name], cwd=ROOT, stdout=out, stderr=subprocess.STDOUT, check=True)
        audit(name, log.read_text(encoding="utf-8"))
    print("Verification passed.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
