import StatementReadingSet
/-! Unit tests for pure helpers. Run with `lake env lean test/Unit.lean`; any failing `#guard` is an error. -/
open StatementReadingSet

-- thousands separators
#guard fmtNat 0 == "0"
#guard fmtNat 999 == "999"
#guard fmtNat 1000 == "1,000"
#guard fmtNat 3443 == "3,443"
#guard fmtNat 250113 == "250,113"
#guard fmtNat 1234567 == "1,234,567"

-- percentages
#guard fmtPct 0.00125 == "0.13%"
#guard fmtPct 0 == "0%"

-- SHA-256 test vectors (FIPS 180-4)
#guard Sha256.hex "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

-- config parsing
#guard (Config.parse "[ci]\ntheorems = [\"A.b\", \"C.d\"]  # comment\nfail_over_lines = 200\n").toOption.map (·.ciTheorems) == some #["A.b", "C.d"]
#guard (Config.parse "[[trust.sources]]\nname = \"x\"\nenabled = true\nnames_file = 'r.txt'\n").toOption.map (·.sources.map (·.enabled)) == some #[true]
