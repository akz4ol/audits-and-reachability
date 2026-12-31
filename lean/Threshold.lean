import Imports
import Mathlib.Data.Fintype.BigOperators

/-! Paper C. A chain is already selected. Fin p entries are zero-based
positions, with column i attached to the chain vertex i.val + 1.
A cut at h deletes the edge h -> h+1, not every edge beyond h. -/
namespace Threshold
abbrev Code (p d : ℕ) := { S : Finset (Fin p) // S.card = d }
variable {p d : ℕ}

inductive Prefix (p h : ℕ) : ℕ → Prop
| start : Prefix p h 0
| step {i : ℕ} : Prefix p h i → i < p → i ≠ h → Prefix p h (i+1)

theorem prefix_iff (h i : ℕ) : Prefix p h i ↔ i ≤ p ∧ i ≤ h := by
  constructor
  · intro hi
    induction hi with
    | start => simp
    | step _ _ _ ih => omega
  · induction i with
    | zero => exact fun _ => .start
    | succ i ih =>
      intro ha
      exact .step (ih (by omega)) (by omega) (by omega)

noncomputable def pos (s : Code p d) : Fin d ↪o Fin p :=
  s.val.orderEmbOfFin s.property

def reaches (s : Code p d) (j : Fin d) (h : Fin p) : Prop :=
  ∃ i : Fin d, j ≤ i ∧ Prefix p h.val ((pos s i).val + 1)

theorem cutoff (s : Code p d) (j : Fin d) (h : Fin p) :
    reaches s j h ↔ pos s j < h := by
  constructor
  · rintro ⟨i, hji, hr⟩
    have hl : pos s j ≤ pos s i := (pos s).monotone hji
    rw [prefix_iff] at hr
    omega
  · intro hl
    exact ⟨j, le_rfl, (prefix_iff _ _).mpr (by omega)⟩

theorem separates {s t : Code p d}
    (same : ∀ j h, reaches s j h ↔ reaches t j h) : s = t := by
  have eqpos : pos s = pos t := by
    ext j
    have H := same j
    simp only [cutoff] at H
    have h₁ := H (pos s j)
    have h₂ := H (pos t j)
    omega
  apply Subtype.ext
  have E := congrArg (fun f : Fin d ↪o Fin p => Finset.univ.image f) eqpos
  simpa [pos, Finset.image_orderEmbOfFin_univ] using E

/-- Theorem 2 after isolating a chain by its sibling cuts. The decoder
can be arbitrary. A finite storage inequality avoids all logarithms. -/
theorem capacity {b t B : ℕ}
    (encode : (Fin b × Fin t → Code p d) → (Fin B → Bool))
    (query : (Fin B → Bool) → Fin b × Fin t → Fin d → Fin p → Prop)
    (correct : ∀ X u j h, query (encode X) u j h ↔ reaches (X u) j h) :
    (p.choose d)^(b*t) ≤ 2^B := by
  have inj : Function.Injective encode := by
    intro X Y e
    funext u
    apply separates
    intro j h
    rw [← correct X u j h, ← correct Y u j h, e]
  simpa [Code, Fintype.card_fun] using Fintype.card_le_of_injective encode inj

/-- Telescoping membership costs. Works for arbitrary materialized edge sets. -/
theorem union_bound {α : Type} [DecidableEq α] (H : ℕ → Finset α) (n : ℕ) :
    ((Finset.range (n+1)).biUnion H).card ≤ (H 0).card +
      ∑ i ∈ Finset.range n, (H (i+1) \ H i).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    let U := (Finset.range (n+1)).biUnion H
    have sub : (Finset.range (n+1+1)).biUnion H ⊆ U ∪ (H (n+1) \ H n) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      rw [Finset.mem_range] at hi
      apply Finset.mem_union.mpr
      by_cases he : i = n+1
      · subst i
        by_cases hn : x ∈ H n
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), hn⟩)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxi,hn⟩)
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hxi⟩)
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ih _))

/-- If successive cuts force all b rows, at least b² minus the initial
storage cap must be added. H tracks only the hub-to-terminal edges. -/
theorem recourse {b S : ℕ} (H : ℕ → Finset (Fin b × Fin b))
    (cap : (H 0).card ≤ S)
    (forced : ∀ i j : Fin b, (i,j) ∈ H (i.val+1)) :
    b*b ≤ S + ∑ i ∈ Finset.range b, (H (i+1) \ H i).card := by
  have sub : Finset.univ ⊆ (Finset.range (b+1)).biUnion H := by
    rintro ⟨i,j⟩ _
    exact Finset.mem_biUnion.mpr ⟨i.val+1,Finset.mem_range.mpr (by omega),forced i j⟩
  have bound := (Finset.card_le_card sub).trans ((union_bound H b).trans
    (Nat.add_le_add_right cap _))
  simpa using bound
end Threshold
#print axioms Threshold.capacity
#print axioms Threshold.recourse
