from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

root = Path(__file__).resolve().parent
compiler = os.getenv("LEAN_BIN", "lean")
allowed = {"Classical.choice", "propext", "Quot.sound"}
reports = set()
pattern = re.compile(r"'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def log(*parts):
    print(*parts, flush=True)


def check(condition, message):
    if not condition:
        raise SystemExit(message)


log("Start", datetime.now(timezone.utc).isoformat())
version = subprocess.check_output([compiler, "--version"], text=True).strip()
log(version)
check(re.search(r"\bversion 4\.19\.0[, ]", version), "Lean 4.19.0 required")
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    check(sha256((root / filename).read_bytes()).hexdigest() == digest, filename)
modules = (root / "modules.txt").read_text().splitlines()
targets = set((root / "endpoints.txt").read_text().splitlines())
check(len(set(modules)) == len(modules), "Duplicate module")
check(set(modules) == {path.stem for path in (root / "lean").glob("*.lean")}, "Module list mismatch")
log("Verified manifest and module set")
with TemporaryDirectory() as build:
    for module in modules:
        source = root / "lean" / (module + ".lean")
        result = subprocess.run(
            [compiler, "--trust=0", "-DwarningAsError=true", "-o", str(Path(build) / (module + ".olean")), source.name],
            cwd=source.parent, env={**os.environ, "LEAN_PATH": build},
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        output = result.stdout
        if result.returncode or "sorryAx" in output or module == "ReviewDay12":
            log(output)
        check(result.returncode == 0 and "sorryAx" not in output, f"Failed {module}")
        matches = pattern.findall(output)
        check(len(matches) == output.count("depends on axioms:") + output.count("does not depend on any axioms"),
              f"Unparsed axiom report in {module}")
        for theorem, axioms in matches:
            unknown = {name.strip() for name in axioms.split(",") if name.strip()} - allowed
            check(not unknown, f"{module} {theorem} {unknown}")
            reports.add(theorem)
        if module == "ReviewDay12":
            check({name for name, _ in matches} == targets, "Missing endpoint")
        log("[ok]", module, len(matches))
log("Modules", len(modules), "distinct reported names", len(reports), "review endpoints", len(targets))
log("Finish", datetime.now(timezone.utc).isoformat())
log("[all ok]")
