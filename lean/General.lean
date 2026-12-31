import Tapes
open MeasureTheory
namespace SpaceBound
open Classical
variable {k b t d p l B : ℕ} {Ω : Type} [MeasurableSpace Ω]
theorem position_tapes (size : b = 2^k) (fit : d * 2^l ≤ p) (pp : 0 < p)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Ω → Family b t d l → Msg B)
    (read : Ω → Msg B → Fin t → Fin d → Failure b t → Bool)
    (err : ∀ x v j (F : Failure b t), F.card ≤ k+1 →
      let bad := {s | (read s (m s x) v j F != decide (Reach k p (blocks x j) F (.sink v))) = true}
      MeasurableSet bad ∧ μ.real bad ≤ ε) :
    rate ε * ↑(b*t*d*l) ≤ (B : ℝ) := by
  let e (s : Ω) (z : (Family b t d l) × (Cells b t d × Fin p)) :=
    let x := z.1
    let a := z.2
    read s (m s x) a.1.1.2 a.1.2 (cuts k p a.1.1.1 a.2.val) != decide (Reach k p (blocks x a.1.2) (cuts k p a.1.1.1 a.2.val) (.sink a.1.1.2))
  obtain ⟨S,rep,w,wp,hw,herr⟩ := compress μ e (by
    intro z
    exact (err _ _ _ _ (budget _ _)).1)
  apply positions fit pp ε hp hu w wp hw (fun s => m (rep s)) (fun s msg a =>
    read (rep s) msg a.1.1.2 a.1.2 (cuts k p a.1.1.1 a.2.val))
  rintro x ⟨⟨⟨u,v⟩,j⟩,h⟩
  have eq : Reach k p (blocks x j) (cuts k p u h.val) (.sink v) ↔
      access p x (((u,v),j),h.val) := by
    rw [graph_cut size]
    constructor
    · rintro ⟨i,hi,a,ja,rfl⟩
      exact ⟨a,ja,hi⟩
    · rintro ⟨a,ja,hi⟩
      exact ⟨_,hi,a,ja,rfl⟩
  have g := (herr (x,(((u,v),j),h))).trans_le (err x v j (cuts k p u h.val) (budget _ _)).2
  simpa only [e,eq] using g
#print axioms position_tapes
theorem optional_tapes (size : b = 2^k)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Ω → (Cells b t d → Bool) → Msg B)
    (read : Ω → Msg B → Fin t → Fin d → Failure b t → Bool)
    (err : ∀ x v j (F : Failure b t), F.card ≤ k+1 →
      let bad := {s | (read s (m s x) v j F != decide (Reach k (d-1) (choices x j) F (.sink v))) = true}
      MeasurableSet bad ∧ μ.real bad ≤ ε) :
    rate ε * ↑(b*t*d) ≤ (B : ℝ) := by
  let e (s : Ω) (z : (Cells b t d → Bool) × (Cells b t d)) :=
    let x := z.1
    let a := z.2
    read s (m s x) a.1.2 a.2 (cuts k (d-1) a.1.1 a.2.val) != decide (Reach k (d-1) (choices x a.2) (cuts k (d-1) a.1.1 a.2.val) (.sink a.1.2))
  obtain ⟨S,rep,w,wp,hw,herr⟩ := compress μ e (by
    intro z
    exact (err _ _ _ _ (budget _ _)).1)
  apply treeOptional size ε hp hu w wp hw (fun s => m (rep s)) (fun s msg a =>
    read (rep s) msg a.1.2 a.2 (cuts k (d-1) a.1.1 a.2.val))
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
  have g := (herr (x,((u,v),j))).trans_le (err x v j (cuts k (d-1) u j.val) (budget _ _)).2
  simpa only [e,eq] using g
#print axioms optional_tapes
