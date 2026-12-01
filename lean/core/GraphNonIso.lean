import Mathlib

namespace IQPNonIso

abbrev V := Fin 10
abbrev Edge := V × V

def graphG : List Edge :=
  [(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
def graphH : List Edge :=
  [(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]

def adj (es : List Edge) (u v : V) : Bool :=
  es.contains (u,v) || es.contains (v,u)

def degree (es : List Edge) (u : V) : Nat :=
  Fintype.card {v : V // adj es u v = true}

-- An adjacency-preserving permutation preserves the cardinality of each neighborhood.
theorem degree_preserved (G H : List Edge) (e : V ≃ V)
    (h : ∀ u v, adj G u v = adj H (e u) (e v)) (u : V) :
    degree G u = degree H (e u) := by
  unfold degree
  let f : {v : V // adj G u v = true} ≃ {v : V // adj H (e u) v = true} :=
    { toFun := fun x => ⟨e x.val, (h u x.val).symm.trans x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        calc
          adj G u (e.symm y.val) = adj H (e u) (e (e.symm y.val)) := h u (e.symm y.val)
          _ = adj H (e u) y.val := by simp
          _ = true := y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Fintype.card_congr f

-- The graph has a triangle containing two vertices of degree two.
def lowTriangle (G : List Edge) : Prop :=
  ∃ u v w : V, adj G u v = true ∧ adj G u w = true ∧
    adj G v w = true ∧ degree G u = 2 ∧ degree G v = 2

instance (G : List Edge) : Decidable (lowTriangle G) := by
  unfold lowTriangle
  infer_instance

theorem lowTriangle_preserved (G H : List Edge) (e : V ≃ V)
    (h : ∀ u v, adj G u v = adj H (e u) (e v)) :
    lowTriangle G → lowTriangle H := by
  rintro ⟨u,v,w,huv,huw,hvw,du,dv⟩
  exact ⟨e u, e v, e w, (h u v).symm.trans huv,
    (h u w).symm.trans huw, (h v w).symm.trans hvw,
    (degree_preserved G H e h u).symm.trans du,
    (degree_preserved G H e h v).symm.trans dv⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem G_has_lowTriangle : lowTriangle graphG := by
  refine ⟨5,6,9, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_no_lowTriangle : ¬ lowTriangle graphH := by
  decide

theorem nonisomorphic : ¬ ∃ e : V ≃ V,
    ∀ u v, adj graphG u v = adj graphH (e u) (e v) := by
  rintro ⟨e,h⟩
  exact H_no_lowTriangle (lowTriangle_preserved graphG graphH e h G_has_lowTriangle)

#print axioms degree_preserved
#print axioms G_has_lowTriangle
#print axioms H_no_lowTriangle
#print axioms nonisomorphic

end IQPNonIso
