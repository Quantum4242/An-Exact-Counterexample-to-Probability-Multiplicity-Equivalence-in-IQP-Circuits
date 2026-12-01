import IQP.CycleDefs
namespace IQPCycleSpaceCertificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem matched_cycle_rows : matchedCycleRows = true := by
  decide +kernel

#print axioms matched_cycle_rows
end IQPCycleSpaceCertificate
