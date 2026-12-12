"""Clean Lean build, transitive axiom audit and empty-environment kernel replay."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
order = "Basic Period Ward Expansion Coverage Game Sharp Classification Maki Recognition Prefixes Results Audit".split()
trusted = {"propext", "Quot.sound", "Classical.choice"}
version = "4.36.0"
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)


def check(cond, message):
    if not cond:
        raise SystemExit(message)


def run(*cmd):
    print("$", *cmd)
    p = subprocess.run(cmd, cwd=build, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    print(p.stdout, end="")
    check(p.returncode == 0, f"Failed with exit {p.returncode}")
    check("warning:" not in p.stdout and "error:" not in p.stdout, "Diagnostic detected")
    print("exit 0")
    return p.stdout


with tempfile.TemporaryDirectory(prefix="band-lean-") as tmp:
    build = Path(tmp)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build)
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    shutil.copyfile(root / "lean-toolchain", build / "lean-toolchain")
    check(f"version {version}," in run("lean", "--version"), "Wrong Lean binary")
    check({f.stem for f in root.glob("*.lean")} == set(order), "Module list changed")
    declarations = []
    for module in order:
        src = root / (module + ".lean")
        s = src.read_text(encoding="utf-8").replace("\r\n", "\n")
        (build / src.name).write_bytes(s.encode())
        print(hashlib.sha256(s.encode()).hexdigest(), src.name)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|extern)\b", s),
              f"Unexpected proof shortcut in {src.name}")
        declarations.extend(re.findall(r"^theorem\s+(\w+)", s, re.M))
    print("Source screen passed. Clean compilation of", len(order), "modules.")
    for module in order:
        output = run("lean", "-o", module + ".olean", module + ".lean")
    lines = output.strip().splitlines()
    audited = []
    for line in lines:
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        check(m, f"Unexpected audit output: {line}")
        check(not m[2] or set(m[2].split(", ")) <= trusted, f"Unexpected axiom: {line}")
        audited.append(m[1].split(".")[-1])
    check(sorted(audited) == sorted(declarations + ["sg", "mex"]), "Incomplete audit")
    print(f"PASS: {len(declarations)} public theorems and 2 definitions. Axiom allowlist:", sorted(trusted))
    replay = run("leanchecker", "--fresh", "--verbose", "Results")
    check("replaying Results with --fresh" in replay, "Replay target was not confirmed")
    print("PASS: fresh replay of Results and its transitive imports.")
