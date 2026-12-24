"""Check coverage of the Lean root and the public theorem reports.

Run with --update after adding or removing modules or public theorems.
The kernel check and the independent declaration audit run separately.
"""

import argparse
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
DECLARATION = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) ([^ \t:(]+)")
LOCAL_IMPORT = re.compile(r"^import PlanarHgas\.(\w+)$", re.MULTILINE)


def theorem_names(source):
    """Read the project's line-oriented namespace and declaration convention."""
    namespace = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        if line.startswith("end ") and namespace and line.split()[1] == namespace[-1]:
            namespace.pop()
        if match := DECLARATION.match(line):
            yield ".".join([*namespace, match.group(1)])


def expected_files(modules):
    deps = {name: set(LOCAL_IMPORT.findall(code)) for name, code in modules.items()}
    imported = set().union(*deps.values())
    if missing := imported - modules.keys():
        raise SystemExit(f"Missing project modules {sorted(missing)}")
    roots = sorted(modules.keys() - imported)
    seen = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        seen.add(name)
        todo.extend(deps[name] - seen)
    if omitted := modules.keys() - seen:
        raise SystemExit(f"Unreachable modules {sorted(omitted)}")
    root = "".join(f"import PlanarHgas.{name}\n" for name in roots)
    lines = [
        "import PlanarHgas", "", "set_option format.width 1000", "",
        "/-! Logical dependencies of the public theorems, grouped by module. -/",
    ]
    names = set()
    for name, code in modules.items():
        reports = list(theorem_names(code))
        if reports:
            lines.extend(["", f"-- {name}.lean"])
        for theorem in reports:
            if theorem in names:
                raise SystemExit(f"Duplicate theorem {theorem}")
            names.add(theorem)
            lines.append(f"#print axioms {theorem}")
    return root, "\n".join(lines) + "\n", len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="rewrite the two indexes")
    args = parser.parse_args()
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if [p["name"] for p in packages if not p["inherited"]] != ["mathlib"]:
        raise SystemExit("Expected only Mathlib as a direct dependency")
    paths = sorted((ROOT / "PlanarHgas").glob("*.lean"))
    modules = {p.stem: p.read_text() for p in paths}
    if not modules:
        raise SystemExit("No proof modules found")
    root, checks, count = expected_files(modules)
    for name, text in [("PlanarHgas.lean", root), ("Checks.lean", checks)]:
        path = ROOT / name
        if args.update:
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            raise SystemExit(f"Stale {name}. Run check_coverage.py --update and rebuild.")
    guards = sum(len(re.findall(r"^#guard\b", s, re.MULTILINE)) for s in modules.values())
    print(f"{len(paths)} modules, {count} public theorem reports, {guards} executable checks")


if __name__ == "__main__":
    main()
