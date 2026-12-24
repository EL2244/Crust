#!/usr/bin/env python3
"""public.py: prints each public function, method, constant and field of each crate, as rustdoc lists them with no feature
and with all features. After a function, method or constant come the ties whose compiled Statement files name its
translation. "impl" marks a tie that names only the record of its trait, "unnamed" an item that is translated and named by
none, and "outside" one that is not translated. public.txt holds the output. It needs cargo and the built ties."""
import json
import os
import re
import subprocess
import tempfile
import tomllib
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
TIES, NOTE = HERE.parent, HERE.parents[2]


def plain(text):
    """A type or trait without paths, lifetimes, constants' suffixes and punctuation."""
    text = re.sub(r"'\w+|\b(?:\w+::)+|\bmut\b|(?<=\d)usize|: usize", "", text)
    return re.sub(r"<>|[\s(),]", "", text)


def whole(text):
    """The same, but with the path in front."""
    return re.match(r"(\w+::)*", text)[0] + plain(text)


def translated():
    """The Lean names of each Rust item, by crate, trait, type or module, and name. A record of a trait has no name."""
    found = defaultdict(set)
    for f in sorted((TIES / "VrfRust").rglob("*.lean")):
        text = f.read_text()
        space = re.search(r"(?m)^namespace (\S+)", text)
        for path, lean in re.findall(r"(?m)^/-- (?:Trait implementation: )?\[(.*)\]:?\n[^\n]*-/\n(?:@\[[^\]]*\]\s*)?(?:impl_)?def (\S+)", text):
            lean = lean.removeprefix("_root_.") if lean.startswith("_root_.") else f"{space[1]}.{lean}"
            crate = path.split("::")[0]
            if inner := re.fullmatch(r"[\w:]+\{(?:impl (.*) for )?(.*)\}(?:::(\w+))?", path):
                trait, owner, member = inner[1] or "", inner[2], inner[3]
            else:
                trait, (owner, member) = "", path.rsplit("::", 1)
            found[crate, plain(trait).split("<")[0], whole(owner), member].add((plain(trait), lean.replace("«", "").replace("»", "")))
    return found


def named():
    """The ties whose statements use each Lean name."""
    files = [f.relative_to(TIES).with_suffix("") for f in sorted((TIES / "VrfRefine").rglob("*.lean"))]
    modules = [".".join(f.parts) for f in files if "Statement" in f.parts]
    run = ["bash", "-c", '. "$0/common.sh"; lean --run "$0/Names.lean" "$@"', HERE, *modules]
    found = defaultdict(set)
    for line in subprocess.run(run, cwd=TIES, check=True, stdout=subprocess.PIPE, text=True).stdout.splitlines():
        module, name = line.split(" ", 1)
        found[name].add(module.split(".")[1])
    return found


def show(t):
    """A type or path of rustdoc, in the form of Rust."""
    if t is None:
        return ""
    if "path" in t:
        args = (t["args"] or {}).get("angle_bracketed", {}).get("args", [])
        args = [a["const"]["expr"] if "const" in a else show(a["type"]) for a in args if "lifetime" not in a]
        return t["path"].split("::")[-1] + (f"<{', '.join(args)}>" if args else "")
    (kind, v), = t.items()
    forms = dict(resolved_path=show, borrowed_ref=lambda v: "&" + show(v["type"]), slice=lambda v: f"[{show(v)}]",
                 array=lambda v: f"[{show(v['type'])}; {v['len']}]", tuple=lambda v: f"({', '.join(map(show, v))})")
    return forms.get(kind, str)(v)


def public(crate, flags, target):
    """The public items, as a kind and a key of the form above."""
    run = ["cargo", "rustdoc", "-q", "--locked", "--lib", *flags, "--", "-Zunstable-options", "--output-format=json", "--document-hidden-items"]
    subprocess.run(run, cwd=crate, check=True, env=dict(os.environ, RUSTC_BOOTSTRAP="1", CARGO_TARGET_DIR=target))
    name = tomllib.loads((crate / "Cargo.toml").read_text())["package"]["name"].replace("-", "_")
    doc = json.loads((Path(target) / "doc" / f"{name}.json").read_text())
    index, inside = doc["index"], set()
    home = lambda t: "".join(part + "::" for part in doc["paths"][str(t["id"])]["path"][:-1]) if t else ""
    for id, item in index.items():
        (kind, v), = item["inner"].items()
        if item["crate_id"] == 0 and kind in ("impl", "trait"):
            inside.update(v["items"])
            if kind == "impl" and (v["is_synthetic"] or v["blanket_impl"]):
                continue
            for member in (index[str(i)] for i in v["items"]):
                (sort, w), = member["inner"].items()
                if kind == "trait" and (w.get("has_body") or w.get("value")) and sort != "assoc_type":
                    yield sort, (name, "", "::".join(doc["paths"][id]["path"]), member["name"])
                elif kind == "impl" and sort != "assoc_type" and member["name"] != "assert_fields_are_eq":
                    yield sort, (name, show(v["trait"]), home(v["for"].get("resolved_path")) + show(v["for"]), member["name"])
        elif item["crate_id"] == 0 and kind == "struct":
            for fields in v["kind"].values() if v["kind"] != "unit" else []:
                for i in filter(None, fields["fields"] if "fields" in fields else fields):
                    yield "field", (name, "", home(item) + item["name"], index[str(i)]["name"])
    for id, item in index.items():
        if item["crate_id"] == 0 and int(id) not in inside and set(item["inner"]) & {"function", "constant", "static", "macro"}:
            yield next(iter(item["inner"])), (name, "", "::".join(doc["paths"][id]["path"][:-1]), item["name"])


lean, users = translated(), named()
with tempfile.TemporaryDirectory() as target:
    for crate in [NOTE / "code" / "primitives"] + sorted(NOTE.glob("designs/*/rust")):
        print("#", crate.relative_to(NOTE))
        lines = set()
        for kind, (name, trait, owner, member) in {*public(crate, [], target), *public(crate, ["--all-features"], target)}:
            label = f"<{owner} as {trait}>::{member}" if trait else f"{owner}::{member}"
            if kind == "field":
                lines.add(f"{label} field")
                continue
            key = (name, trait.split("<")[0], whole(owner))
            names = lambda part: {n for t, n in lean[*key, part] if t.startswith(plain(trait).removesuffix(">"))}
            ties = lambda part: {t for n in names(part) for t in users[n]}
            said = sorted(ties(member)) + sorted(f"impl:{t}" for t in ties(None) - ties(member) if trait)
            lines.add(f"{label} {' '.join(said) or 'unnamed' if names(member) else 'outside'}")
        print("\n".join(sorted(lines)))
