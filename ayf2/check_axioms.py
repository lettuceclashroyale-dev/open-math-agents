"""Check Lean's printed axiom dependencies for both public theorems."""
import re
import sys
from pathlib import Path

allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
targets = ["AYF2.Analytic.lemma_3_2", "AYF2.Analytic.corollary_3_3"]
log = Path(sys.argv[1]).read_text()

for target in targets:
    pattern = rf"'{re.escape(target)}' depends on axioms: \[([^\]]*)\]"
    match = re.search(pattern, log)
    if match is None:
        if f"'{target}' does not depend on any axioms" in log:
            dependencies = set()
        else:
            raise SystemExit(f"Missing axiom report for {target}")
    else:
        dependencies = {name.strip() for name in match.group(1).split(",") if name.strip()}
    unexpected = dependencies - allowed_axioms
    if unexpected:
        raise SystemExit(f"Unexpected axioms for {target}: {sorted(unexpected)}")
    print(f"Axiom audit passed for {target}: {sorted(dependencies)}")
