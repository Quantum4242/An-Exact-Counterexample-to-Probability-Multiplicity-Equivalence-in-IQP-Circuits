import IQP.CycleDefs

namespace IQPCycleSpaceCertificate

/-- Column k packs 1024 counts into successive three-bit fields. -/
def unpack (cols : List Nat) (x k : Nat) : Nat :=
  (cols[k]! >>> (3*x)) % 8

def Agrees (a b : Nat → Nat → Nat) : Prop :=
  ∀ x, x < 1024 → ∀ k, k < 12 → a x k = b x k

def checkTable (a b : Nat → Nat → Nat) : Bool :=
  (List.range 12).all fun k => (List.range 1024).all fun x => a x k == b x k

theorem checked {a b} (h : checkTable a b = true) : Agrees a b := by
  intro x hx k hk
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)) x (List.mem_range.mpr hx))

theorem advance {a b d} {e : Edge} (he : edgeMask e < 1024)
    (hab : Agrees a b) (h : Agrees (recurrenceStep b e) d) :
    Agrees (recurrenceStep a e) d := by
  intro x hx k hk
  rw [← h x hx k hk]
  have hy := Nat.xor_lt_two_pow (n := 10) hx he
  cases k with
  | zero => simp only [recurrenceStep, hab x hx 0 hk]
  | succ j =>
    change a x (j+1) + a (Nat.xor x (edgeMask e)) j = b x (j+1) + b (Nat.xor x (edgeMask e)) j
    rw [hab x hx (j+1) hk, hab (Nat.xor x (edgeMask e)) hy j (by omega)]

theorem checkRows {es : List Edge} {b} {p : Nat → List Nat}
    (h : Agrees (recurrenceTable es) b)
    (hp : ((List.range 1024).all fun x => ((List.range 12).map (b x)) == p x) = true) :
    ((List.range 1024).all fun x => recurrenceRow es x == p x) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply beq_iff_eq.mpr
  apply Eq.trans _ (beq_iff_eq.mp (List.all_eq_true.mp hp x hx))
  apply List.map_congr_left
  intro k hk
  exact h x (List.mem_range.mp hx) k (List.mem_range.mp hk)

end IQPCycleSpaceCertificate


