import Graph
namespace SpaceBound
open Classical
variable {k b t d p l B : ℕ} {Ω : Type} [Fintype Ω]
abbrev Failure (b t : ℕ) := Finset (V b t × V b t)
def blocks (x : Family b t d l) (j : Fin d) : Exits b t :=
  fun u i v => ∃ a : Fin d, j ≤ a ∧ i = loc x ((u,v),a)+1
def choices (x : Cells b t d → Bool) (j : Fin d) : Exits b t :=
  fun u i v => ∃ a : Fin d, j ≤ a ∧ i = a.val ∧ x ((u,v),a) = true

theorem position_space (size : b = 2^k) (fit : d * 2^l ≤ p) (pp : 0 < p)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (m : Ω → Family b t d l → Msg B)
    (read : Ω → Msg B → Fin t → Fin d → Failure b t → Bool)
    (err : ∀ x v j (F : Failure b t), F.card ≤ k+1 → ∑ s, w s * bit (read s (m s x) v j F !=
      decide (Reach k p (blocks x j) F (.sink v))) ≤ ε) :
    rate ε * ↑(b*t*d*l) ≤ (B : ℝ) := by
  apply positions fit pp ε hp hu w wp hw m (fun s msg a =>
    read s msg a.1.1.2 a.1.2 (cuts k p a.1.1.1 a.2.val))
  rintro x ⟨⟨⟨u,v⟩,j⟩,h⟩
  have eq : Reach k p (blocks x j) (cuts k p u h.val) (.sink v) ↔
      access p x (((u,v),j),h.val) := by
    rw [graph_cut size]
    constructor
    · rintro ⟨i,hi,a,ja,rfl⟩
      exact ⟨a,ja,hi⟩
    · rintro ⟨a,ja,hi⟩
      exact ⟨_,hi,a,ja,rfl⟩
  simpa only [eq] using err x v j _ (budget (k := k) (p := p) u h.val)

theorem optional_space (size : b = 2^k)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (m : Ω → (Cells b t d → Bool) → Msg B)
    (read : Ω → Msg B → Fin t → Fin d → Failure b t → Bool)
    (err : ∀ x v j (F : Failure b t), F.card ≤ k+1 → ∑ s, w s * bit (read s (m s x) v j F !=
      decide (Reach k (d-1) (choices x j) F (.sink v))) ≤ ε) :
    rate ε * ↑(b*t*d) ≤ (B : ℝ) := by
  apply treeOptional size ε hp hu w wp hw m (fun s msg a =>
    read s msg a.1.2 a.2 (cuts k (d-1) a.1.1 a.2.val))
  rintro x ⟨⟨u,v⟩,j⟩
  have eq : Reach k (d-1) (choices x j) (cuts k (d-1) u j.val) (.sink v) ↔
      optionalPath k x ((u,v),j) := by
    rw [graph_cut size,optional_iff size]
    constructor
    · rintro ⟨i,hi,a,ja,rfl,e⟩
      rw [Threshold.prefix_iff] at hi
      have h : j = a := by omega
      subst j; exact e
    · intro h
      exact ⟨j.val,(Threshold.prefix_iff _ _).mpr ⟨by omega,le_rfl⟩,j,le_rfl,rfl,h⟩
  simpa only [eq] using err x v j _ (budget (k := k) (p := d-1) u j.val)
#print axioms position_space
#print axioms optional_space
