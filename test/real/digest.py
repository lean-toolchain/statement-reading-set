"""Reduce srs JSON output to a digest that tracks behavior without copying project source text."""
import json, sys

d = json.load(open(sys.argv[1]))
out = []
for r in d["results"]:
    out.append({
        "root": r["root"],
        "summary": {k: r["summary"][k] for k in ("read_decls", "read_lines", "closure_decls", "closure_lines")},
        "read": [{
            "name": i["name"], "kind": i["kind"], "lines": i["lines"], "file": i["file"],
            "struct_hash": i["struct_hash"], "private": i.get("private", False),
            "used_by": i["used_by"],
            "warnings": [[w["code"], w.get("related")] for w in i["warnings"]],
            "suggestions": [[s["code"], s.get("replace_with"), s.get("saves_lines")] for s in i["suggestions"]],
        } for i in r["read"]],
        "folded": {f["source"]: f["count"] for f in r["folded"]},
        "axioms": r["axioms"],
        "warnings": [[w["code"], w.get("related")] for w in r["warnings"]],
    })
json.dump({"toolchain": d["inputs"]["toolchain"], "results": out}, open(sys.argv[2], "w"),
          indent=1, sort_keys=True, ensure_ascii=False)
open(sys.argv[2], "a").write("\n")
