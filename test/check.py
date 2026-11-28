"""Acceptance checks for srs on the fixture package (design/testing.md)."""
import json, sys

def load(p):
    return {r["root"]: r for r in json.load(open(p))["results"]}

fails = []
def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond: fails.append(msg)

def names(r): return [i["name"] for i in r["read"]]
def folded(r, src): return next(f for f in r["folded"] if f["source"] == src)

def main(a_path, b_path):
    a_raw, b_raw = open(a_path, "rb").read(), open(b_path, "rb").read()
    check(a_raw == b_raw, "determinism: two runs on the same commit are byte-identical")
    R = load(a_path)

    r = R["Fixture.mathlibOnly"]
    check(r["summary"]["read_decls"] == 0, "Mathlib-only statement: read_decls = 0")
    check(folded(r, "trusted:mathlib")["count"] > 0, "Mathlib-only statement: Mathlib fold is non-empty")

    r = R["Fixture.usesNice"]
    check("Fixture.helperLemma" not in names(r), "proof irrelevance: helperLemma (used only in a proof) is not read")
    check("Fixture.zeroBelow" in names(r), "proof irrelevance: zeroBelow itself is read")
    prime = next(i for i in r["read"] if i["name"] == "Fixture.Prime")
    check(any(w["code"] == "name-clash" and w["related"] == "Nat.Prime" for w in prime["warnings"]),
          "name clash: Fixture.Prime warns against Nat.Prime")
    order = names(r)
    check(order.index("Fixture.Prime") < order.index("Fixture.Nice") and
          order.index("Fixture.zeroBelow") < order.index("Fixture.Nice"),
          "order: dependencies come before dependents")
    nice = next(i for i in r["read"] if i["name"] == "Fixture.Nice")
    check(nice["used_by"] == ["Fixture.usesNice"], "used_by of Nice is the root")

    r = R["Fixture.usesInstance"]
    check("Fixture.instAddPt" in names(r), "instance: custom Add instance is read")
    inst = next(i for i in r["read"] if i["name"] == "Fixture.instAddPt")
    check(inst["kind"] == "instance", "instance: kind = instance")

    r = R["Fixture.usesIdentical"]
    ident = folded(r, "identical")["decls"]
    check(any(d["name"] == "Fixture.MyCard" and d["identical_to"] == "Finset.card" for d in ident),
          "structural identity: MyCard folds as identical to Finset.card")
    check("Fixture.MyCard" not in names(r), "structural identity: MyCard is not read")
    check(any(w["code"] == "reuse-identical" and w["related"] == "Finset.card" for w in r["warnings"]),
          "structural identity: reuse suggestion is emitted")

    r = R["Fixture.usesNearCopy"]
    check("Fixture.MyCard2" in names(r), "structural identity: a one-token difference is not folded")

    h1 = {i["name"]: i["struct_hash"] for i in R["Fixture.usesMutual"]["read"]}
    h2 = {i["name"]: i["struct_hash"] for i in R["Fixture.usesMutual'"]["read"]}
    check(h1["Fixture.Ev"] == h2["Fixture.Ev'"] and h1["Fixture.Od"] == h2["Fixture.Od'"],
          "mutual inductives: renamed pair has identical hashes")
    check(h1["Fixture.Ev"] != h1["Fixture.Od"], "mutual inductives: members differ from each other")

    r = R["Fixture.usesNotation"]
    check(any(i["kind"] == "notation" and "⊞" in i["source"] for i in r["read"]),
          "notation: custom notation in the signature is listed")

    # --- regressions found on real projects ---
    r = R["Fixture.usesAuxNames"]
    for n in ["Fixture.eq_foo", "Fixture.proof_bar", "Fixture.match_baz", "Fixture._hidden"]:
        check(n in names(r), f"aux-looking user names stay visible: {n} is read")

    r = R["Fixture.usesSynonym"]
    check("Fixture.Rev" in names(r), "type synonym: Rev is read, not folded as identical to Id")
    check(not folded(r, "identical")["decls"], "type synonym: nothing folded as identical")
    check(not any(s for i in r["read"] for s in i["suggestions"]) and
          not any(w["code"] == "reuse-identical" for w in r["warnings"]),
          "type synonym: no reuse suggestion")

    r = R["Fixture.usesBox"]
    clashes = [(i["name"], w["related"]) for i in r["read"] for w in i["warnings"] if w["code"] == "name-clash"]
    check(clashes == [], f"name-clash: unrelated Box.map / Box.instAdd raise no clash (got {clashes})")
    r = R["Fixture.usesNice"]
    check(any(w["code"] == "name-clash" for i in r["read"] if i["name"] == "Fixture.Prime" for w in i["warnings"]),
          "name-clash: Fixture.Prime vs Nat.Prime is still reported")

    r = R["Fixture.usesNsConcepts"]
    rel = {i["name"]: [w["related"] for w in i["warnings"] if w["code"] == "name-clash"] for i in r["read"]}
    check(rel.get("Fixture.Ns.Injective") == ["Function.Injective"],
          f"name-clash: Ns.Injective is flagged against Function.Injective (got {rel.get('Fixture.Ns.Injective')})")
    check(rel.get("Fixture.Ns.Monotone") == ["Monotone"],
          f"name-clash: Ns.Monotone is flagged against root-level Monotone (got {rel.get('Fixture.Ns.Monotone')})")
    r = R["Fixture.usesBoxNeg"]
    clashes = [(i["name"], w["related"]) for i in r["read"] for w in i["warnings"] if w["code"] == "name-clash"]
    check(clashes == [], f"name-clash: Box.neg implementing Neg.neg is not flagged (got {clashes})")

    r = R["Fixture.usesPrivate'"]
    hid = [i for i in r["read"] if "hiddenImpl" in i["name"]]
    check(len(hid) == 1 and hid[0]["name"] == "Fixture.hiddenImpl" and hid[0].get("private") is True,
          "private: shown as Fixture.hiddenImpl with private = true")

    r = R["Fixture.usesDeriving"]
    check(not any("ctorIdx" in n for n in names(r)), "deriving: generated ctorIdx is not listed")
    check(not any(w["code"] in ("opaque-unfoldable", "name-clash") for i in r["read"] for w in i["warnings"]),
          "deriving: no spurious warnings on generated declarations")

def cli_check(stderr_path, code):
    err = open(stderr_path).read()
    check(code == 2, "unknown names: exit code 2")
    check("Fixture.nope1" in err and "Fixture.nope2" in err, "unknown names: every unknown name is reported at once")
    lines = err.splitlines()
    i = next((k for k, l in enumerate(lines) if "usesNice" in l and "unknown" in l), None)
    check(i is not None and lines[i + 1].strip() == "Fixture.usesNice",
          "suggestions: a name missing its namespace suggests the qualified name first")

def diff_check(diff_path, code):
    d = json.load(open(diff_path))
    t = next(t for t in d["theorems"] if t["root"] == "Fixture.usesNice")
    check(t["added"] == ["Fixture.Extra"], "diff: added = [Extra]")
    check(t["removed"] == ["Fixture.zeroBelow"], "diff: removed = [zeroBelow]")
    # Merkle hash: Nice's body changed and it depends on Prime, so both change
    check(t["changed"] == ["Fixture.Nice", "Fixture.Prime"], "diff: changed = [Nice, Prime] (struct_hash changed)")
    check(t["delta"]["read_lines"] > 0, "diff: positive line delta")
    check(code == 1, "diff: --fail-over-lines 0 exits with 1")

if __name__ == "__main__":
    if sys.argv[1] == "cli":
        cli_check(sys.argv[2], int(sys.argv[3]))
    elif sys.argv[1] == "diff":
        diff_check(sys.argv[2], int(sys.argv[3]))
    else:
        main(sys.argv[1], sys.argv[2])
    sys.exit(1 if fails else 0)
