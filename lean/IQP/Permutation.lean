import IQP.CycleDefs
namespace IQPCycleSpaceCertificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mate_perm : mate.Perm (List.range 1024) := by
  apply List.isPerm_iff.mp
  decide +kernel

#print axioms mate_perm
end IQPCycleSpaceCertificate
