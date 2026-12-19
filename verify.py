"""Rebuild, check all public proofs, replay the project and run finite checks."""
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {"CS.admissible", "CS.gap_bound", "CS.maximum", "CS.optimal_constant",
           "CS.stability", "CS.optimal_stability_order", "CS.exact_stability",
           "CS.exact_stability_sharp"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd):
    print("$", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    print(p.stdout, end="", flush=True)
    p.check_returncode()
    return p.stdout


def theorems(path, namespace="CS"):
    return {namespace + "." + n for n in
            re.findall(r"^(?:theorem|lemma) (\w+)", path.read_text(), re.M)}


def preflight():
    conf = json.loads((ROOT / "comparator.json").read_text())
    require(conf["challenge_module"] == "Challenge" and conf["solution_module"] == "Solution"
            and set(conf["theorem_names"]) == TARGETS and len(conf["theorem_names"]) == len(TARGETS)
            and not conf["definition_names"] and set(conf["permitted_axioms"]) == STANDARD,
            "Unexpected Comparator configuration")
    challenge = ROOT / "Challenge.lean"
    solution = ROOT / "Solution.lean"
    require(theorems(challenge) == theorems(solution) == TARGETS, "Target mismatch")
    imports = re.findall(r"^(?:public )?import (\S+)", challenge.read_text(), re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports),
            "Challenge imports an unexpected module")
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("Connected/*.lean"), *ROOT.glob("tests/*.lean")]
    for path in sources:
        if path == challenge:
            require(len(re.findall(r"\bsorry\b", path.read_text())) == len(TARGETS),
                    "Unexpected number of specification holes")
            continue
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by)\b",
                              path.read_text()), "Unexpected proof shortcut in " + path.name)
    proofs = [solution, *sorted(ROOT.glob("Connected/*.lean"))]
    public = set().union(*(theorems(path) for path in proofs))
    print(f"Checked {len(sources)} Lean files, {len(public)} public results and {len(TARGETS)} targets.")
    return public


def audit(file, expected):
    out = run("lake", "env", "lean", "-DwarningAsError=true", file)
    seen = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        seen.add(name)
        extra = {a.strip() for a in raw.split(",")} - STANDARD
        require(not extra, f"Unexpected axioms for {name}: {extra}")
    for name in re.findall(r"'([^']+)' does not depend on any axioms", out):
        seen.add(name)
    require(seen == expected, f"Audit mismatch: {seen ^ expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--comparator", action="store_true", help="Run sandboxed Comparator and all five external checkers")
    parser.add_argument("--algebra", action="store_true", help="Also run the supplementary symbolic checks with SymPy")
    args = parser.parse_args()
    require(__debug__, "Please run with Python assertions enabled")
    public = preflight()
    version = run("lean", "--version")
    require("version 4.37.0," in version, "Please use the pinned toolchain")
    run("lake", "build")
    run("lake", "build", "Challenge")
    audit("Audit.lean", public)
    audit("StatementCheck.lean", theorems(ROOT / "StatementCheck.lean", "StatementCheck"))
    audit("tests/Profile200.lean", theorems(ROOT / "tests/Profile200.lean", "Profile200"))
    output = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean")
    require("Kernel replay passed." in output and
            set(re.findall(r"OK  (CS\.\w+)", output)) == public, "Incomplete replay")
    with tempfile.TemporaryDirectory() as d:
        for name, result in [
            ("exhaustive", "PASS 2131016 graphs, 60515692 triples"),
            ("stability", "PASS stability: 2131016 graphs, 10109098 eligible (G,r) pairs, 19 sharpness examples")
        ]:
            binary = str(Path(d) / name)
            run("g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                f"tests/{name}.cpp", "-o", binary)
            require(result in run(binary), f"Incomplete {name} test")
    run(sys.executable, "tests/six.py")
    if args.algebra:
        run(sys.executable, "tests/algebra.py")
    if args.comparator:
        run("lake", "comparator", "--config", "comparator.json", "--paranoid")
    print("All requested verification steps passed.")


if __name__ == "__main__":
    main()
