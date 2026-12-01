import IQP.CycleDefs
namespace IQPCycleSpaceCertificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fiber_complete_G : fiberCompleteG = true := by
  decide +kernel

#print axioms fiber_complete_G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fiber_complete_H : fiberCompleteH = true := by
  decide +kernel

#print axioms fiber_complete_H
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fiber_sound_G : fiberSoundG = true := by
  decide +kernel

#print axioms fiber_sound_G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fiber_sound_H : fiberSoundH = true := by
  decide +kernel

#print axioms fiber_sound_H
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem boundary_even_G : boundaryEvenG = true := by
  decide +kernel

#print axioms boundary_even_G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem boundary_even_H : boundaryEvenH = true := by
  decide +kernel

#print axioms boundary_even_H
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cycle_toggles_nodup_G : cycleTogglesNodupG = true := by
  decide +kernel

#print axioms cycle_toggles_nodup_G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cycle_toggles_nodup_H : cycleTogglesNodupH = true := by
  decide +kernel

#print axioms cycle_toggles_nodup_H
end IQPCycleSpaceCertificate
