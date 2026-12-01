"""Generate Lean witnesses. Lean checks each step against the gate recurrence."""
from pathlib import Path
from verify_iqp_cycle_space import G, H

ROOT = Path(__file__).resolve().parents[1] / "IQP"

def generate(label, edges):
    lines = ["import IQP.TableCheck", "", "namespace IQPCycleSpaceCertificate",
             f"namespace Witness{label}", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 65536", ""]
    rows = [[0] * 12 for _ in range(1024)]
    rows[0][0] = 1
    state, lookup, proof = "recurrenceInit", "recurrenceInit", "fun _ _ _ _ => rfl"
    for stage, (u, v) in enumerate(edges, 1):
        mask = (1 << u) + (1 << v)
        rows = [[row[k] + (rows[x ^ mask][k-1] if k else 0) for k in range(12)]
                for x, row in enumerate(rows)]
        assert max(map(max, rows)) < 8
        cols = [sum(row[k] << (3*x) for x, row in enumerate(rows)) for k in range(12)]
        lines.extend([f"private def table{stage} := unpack [",
                      "  " + ",\n  ".join(hex(n) for n in cols) + "]",
                      f"private def state{stage} := recurrenceStep {state} ({u},{v})",
                      f"private theorem step{stage} : checkTable (recurrenceStep {lookup} ({u},{v})) table{stage} = true := by decide +kernel",
                      f"private theorem agrees{stage} : Agrees state{stage} table{stage} :=",
                      f"  advance (e := ({u},{v})) (by decide) ({proof}) (checked step{stage})", ""])
        state, lookup, proof = f"state{stage}", f"table{stage}", f"agrees{stage}"
    lines += [f"end Witness{label}", f"open Witness{label}",
              f"theorem recurrence_matches_cycle_{label} : recurrenceMatchesCycle{label} = true :=",
              f"  checkRows (es := graph{label}) (p := predictedRow{label}) agrees11 (by decide +kernel)",
              f"#print axioms recurrence_matches_cycle_{label}", "end IQPCycleSpaceCertificate"]
    (ROOT / f"Rows{label}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")

if __name__ == "__main__":
    generate("G", G)
    generate("H", H)
