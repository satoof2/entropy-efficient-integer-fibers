#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
work=$(mktemp -d)
work=$(cd "$work" && pwd)
trap 'rm -rf "$work"' EXIT

# Keep the user's build tree intact. Only the pinned dependencies are shared.
case "${1:-}" in
  --fresh)
    mkdir "$work/.lake"
    ln -s "$PWD/.lake/packages" "$work/.lake/packages"
    cp -R EntropyFiber EntropyFiber.lean Audit.lean lakefile.toml lake-manifest.json lean-toolchain "$work/"
    cd "$work"
    ;;
  "") ;;
  *) echo "Usage: $0 [--fresh]" >&2; exit 2 ;;
esac

tests=()
for file in EntropyFiber/Test/*.lean; do
  name=${file##*/}
  tests+=("EntropyFiber.Test.${name%.lean}")
done
lake build EntropyFiber "${tests[@]}" | tee "$work/build.log"
lake env lean Audit.lean | tee "$work/report.log"
python3 - "$work" <<'PY'
import json, re, subprocess, sys
from pathlib import Path

work = Path(sys.argv[1])
packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
for pkg in packages:
    directory = Path(".lake/packages") / pkg["name"].strip("«»")
    def git(*args):
        return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()
    if git("rev-parse", "HEAD") != pkg["rev"] or git("status", "--porcelain", "-uno"):
        sys.exit(f"Dependency differs from manifest: {directory}")
print(f"Checked {len(packages)} dependency revisions and tracked files")

allowed = {"propext", "Classical.choice", "Quot.sound"}
def check(label, log, sources):
    expected = sum(len(re.findall(r"^#print axioms ", p.read_text(), re.M)) for p in sources)
    results = re.findall(r"'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    if not expected or len(results) != expected:
        sys.exit(f"{label}: got {len(results)} axiom reports, expected {expected}")
    for name, line in results:
        extra = set(line.replace(",", " ").split()) - allowed
        if extra:
            sys.exit(f"{name}: unexpected axioms {extra}")
    print(f"{label}: checked {expected} axiom reports")
    return {name for name, _ in results}

sources = Path("EntropyFiber").rglob("*.lean")
log = (work / "build.log").read_text()
check("Project", "\n".join(line for line in log.splitlines() if "info: EntropyFiber/" in line), sources)
names = check("Audit", (work / "report.log").read_text(), [Path("Audit.lean")])
for name in ("Exact.theoremAB", "Proximity.theoremC", "Modes.allModes_bitMachine",
             "Modes.allModes_empty", "Refined.theoremD"):
    if "EntropyFiber." + name not in names:
        sys.exit(f"Missing audit for {name}")
PY
