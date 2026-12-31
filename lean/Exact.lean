import Population
namespace SpaceBound
open Threshold
variable {k b t d p B : ℕ}
def exactEdges (x : Fin b × Fin t → Code p d) (j : Fin d) : Exits b t :=
  fun u i v => ∃ a : Fin d, j ≤ a ∧ i = (pos (x (u,v)) a).val+1
theorem exact_space (size : b = 2^k)
    (m : (Fin b × Fin t → Code p d) → Msg B)
    (read : Msg B → Fin t → Fin d → Failure b t → Prop)
    (ok : ∀ x v j (F : Failure b t), F.card ≤ k+1 → (read (m x) v j F ↔
      SpaceBound.Reach k p (exactEdges x j) F (.sink v))) :
    (p.choose d)^(b*t) ≤ 2^B := by
  apply capacity m (fun msg a j h => read msg a.2 j (cuts k p a.1 h.val))
  rintro x ⟨u,v⟩ j h
  rw [ok _ _ _ _ (budget _ _),graph_cut size]
  constructor
  · rintro ⟨i,hi,a,ja,rfl⟩
    exact ⟨a,ja,hi⟩
  · rintro ⟨a,ja,hi⟩
    exact ⟨_,hi,a,ja,rfl⟩
#print axioms exact_space
