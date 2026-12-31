import Imports
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Audit
open Real

/-- No division or log assumptions at coordinates with zero grid weight. -/
lemma coordinate (a y z : ℝ) (hy : 0 ≤ y) (ha : y ≤ a) (hz : 0 ≤ z)
    (hs : 0 < y → 0 < z) :
    a^2 + y^2 * log (z/a^2) ≤ z + 4*(a-y)^2 := by
  by_cases e : y = 0
  · subst y
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, sub_zero]
    nlinarith [sq_nonneg a]
  have h : 0 < y := lt_of_le_of_ne hy (Ne.symm e)
  have p : 0 < a := lt_of_lt_of_le h ha
  have r := hs h
  have l : log (z/a^2) = log (z/y^2) + log (y^2/a^2) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h1 : y^2 * log (z/y^2) ≤ z-y^2 := by
    have w := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < z/y^2 by positivity)) (sq_nonneg y)
    apply w.trans
    exact le_of_eq (by field_simp)
  have h2 : y^2 * log (y^2/a^2) ≤ y^2*(y^2/a^2-1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (sq_nonneg _)
  have h3 : a^2-y^2+y^2*(y^2/a^2-1) ≤ 4*(a-y)^2 := by
    have w : (a+y)^2 ≤ 4*a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 3*a+y by linarith)]
    have k := mul_le_mul_of_nonneg_left w (sq_nonneg (a-y))
    field_simp
    linarith
  rw [l, mul_add]
  linarith

/-- Unnormalised directions give a factor 4 instead of the paper's previous 36.
a² denotes an optimum contribution divided by the optimum score, z is the
chosen direction's normalized-by-optimum contribution. -/
theorem grid_bound {q : ℕ} (a y z : Fin q → ℝ) (δ : ℝ)
    (norm : ∑ i, (a i)^2 = 1)
    (rounded : ∀ i, 0 ≤ y i ∧ y i ≤ a i ∧ a i - y i ≤ δ)
    (nonneg : ∀ i, 0 ≤ z i) (support : ∀ i, 0 < y i → 0 < z i)
    (gain : 0 ≤ ∑ i, (y i)^2 * log (z i/(a i)^2)) :
    1 - 4*(q:ℝ)*δ^2 ≤ ∑ i, z i := by
  have h : ∀ i, (a i)^2 + (y i)^2 * log (z i/(a i)^2) ≤ z i + 4*δ^2 := by
    intro i
    obtain ⟨n,b,c⟩ := rounded i
    apply (coordinate _ _ _ n b (nonneg i) (support i)).trans
    nlinarith [sq_le_sq' (show -δ ≤ a i-y i by linarith) c]
  have w := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, norm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w
  linarith
end Audit
#print axioms Audit.grid_bound
