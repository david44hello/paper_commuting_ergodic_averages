#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00
"""Check all mapped claims and compare their Lean reports with AUDIT.md."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|extern|implemented_by|csimp|native_decide|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native")
LINE = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", re.M)


def validate(ok, message):
    if not ok:
        raise ValueError(message)


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(newline="", encoding="utf-8") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    names = [row["lean_decl"] for row in rows]
    validate(len(set(names)) == len(names) > 0, "Invalid claim count")
    for name in names:
        validate(re.fullmatch(r"PoissonSuspensions(\.[A-Za-z_][A-Za-z_0-9]*)+", name), name)
    config = json.loads((ROOT / "comparator.json").read_text())
    compared = [row["lean_decl"] for row in rows if row["comparator"] == "yes"]
    validate(compared == config["theorem_names"], "Claim list differs from comparator.json")
    validate(set(config["permitted_axioms"]) == ALLOWED, "Different axiom policy")
    return names, compared


def scan(compared):
    for path in sorted(ROOT.rglob("*.lean")):
        relative = path.relative_to(ROOT)
        if ".lake" in relative.parts or ".git" in relative.parts:
            continue
        code = path.read_text()
        if relative.as_posix() == "RegistryChallenge.lean":
            targets = re.findall(r"^theorem (\w+)", code, re.M)
            validate(["PoissonSuspensions." + s for s in targets] == compared, "Challenge names")
            code, count = re.subn(r"^  sorry$", "", code, flags=re.M)
            validate(count == len(compared), "Challenge proof slots")
        match = BAD.search(code)
        validate(match is None, f"Disallowed declaration or token in {relative}: {match}")


def parse(names, output):
    table = {}
    for name, deps in LINE.findall(output):
        validate(name not in table, f"Duplicate report {name}")
        table[name] = {value.strip() for value in deps.split(",") if value.strip()}
        validate(table[name] <= ALLOWED, f"Extra axioms for {name}: {table[name] - ALLOWED}")
    validate(set(names) == set(table), f"Missing or unexpected reports: {set(names) ^ set(table)}")
    return table


def report(names):
    source = "import PoissonSuspensions\n" + "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source,
                            text=True, stdout=subprocess.PIPE, check=True)
    table = parse(names, result.stdout)
    lines = ["# Axiom dependencies", "", "The mathematical hypotheses are in the statement types.",
             "See [the claim map](CLAIM_MAP.tsv) for scope.", "",
             "| Declaration | Lean axioms |", "| --- | --- |"]
    for name in names:
        labels = ", ".join(sorted(table[name])) or "None"
        lines.append(f"| {name} | {labels} |")
    return "\n".join(lines) + "\n"


def test():
    good = "'A' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
    validate(parse(["A"],good)["A"] == ALLOWED, "Multiline report")
    for text in ["", good+"\n"+good, good.replace("propext","sorryAx")]:
        try:
            parse(["A"], text)
        except ValueError:
            continue
        raise AssertionError("Accepted a bad report")
    print("PASS Report controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for flag in ["test", "scan", "markdown"]:
        modes.add_argument("--" + flag, action="store_true")
    args = parser.parse_args()
    if args.test:
        return test()
    names, compared = claims()
    scan(compared)
    if args.scan:
        return print("PASS Source and claim list.")
    content = report(names)
    if args.markdown:
        return print(content, end="")
    validate((ROOT / "AUDIT.md").read_text() == content, "Audit report changed")
    print(f"PASS Axiom audit of {len(names)} declarations.")


if __name__ == "__main__":
    main()
