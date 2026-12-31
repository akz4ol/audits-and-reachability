import Grid

namespace Audit
open Real

/-- A maximized product dominates the one at the optimum of the arithmetic score.
Zero exponents are handled even when both base scores are zero. -/
theorem product_certificate {q : ℕ} (a z : Fin q → ℝ) (w : Fin q → ℕ)
    (c δ : ℝ) (hc : 0 < c)
    (norm : ∑ i, (a i)^2 = 1)
    (rounded : ∀ i, 0 ≤ c * w i ∧ c * w i ≤ a i ∧ a i - c * w i ≤ δ)
    (nonneg : ∀ i, 0 ≤ z i)
    (better : (∏ i, ((a i)^2)^(w i ^ 2)) ≤ ∏ i, (z i)^(w i ^ 2)) :
    1 - 4*(q:ℝ)*δ^2 ≤ ∑ i, z i := by
  have posA : ∀ i, 0 < ((a i)^2)^(w i ^ 2) := by
    intro i
    by_cases e : w i = 0
    · simp [e]
    have hp : (0:ℝ) < w i := by exact_mod_cast Nat.pos_of_ne_zero e
    have ha := lt_of_lt_of_le (mul_pos hc hp) (rounded i).2.1
    positivity
  have posP := Finset.prod_pos (s := Finset.univ) (fun i _ => posA i)
  have nz := (lt_of_lt_of_le posP better).ne'
  have nzZ : ∀ i ∈ Finset.univ, (z i)^(w i ^ 2) ≠ 0 := Finset.prod_ne_zero_iff.mp nz
  have posZ : ∀ i, w i ≠ 0 → 0 < z i := by
    intro i he
    refine lt_of_le_of_ne (nonneg i) ?_
    intro h
    have u := nzZ i (Finset.mem_univ i)
    simp [← h, he] at u
  have hlog := log_le_log posP better
  rw [Real.log_prod (fun i _ => (posA i).ne'), Real.log_prod nzZ] at hlog
  apply grid_bound a (fun i => c * w i) z δ norm rounded nonneg
  · intro i h
    apply posZ
    intro he
    simp [he] at h
  · have g := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hlog)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum] at g
    refine le_trans g (le_of_eq (Finset.sum_congr rfl ?_))
    intro i _
    by_cases e : w i = 0
    · simp [e]
    have hp : (0:ℝ) < w i := by exact_mod_cast Nat.pos_of_ne_zero e
    have ha := lt_of_lt_of_le (mul_pos hc hp) (rounded i).2.1
    rw [Real.log_div (posZ i e).ne' (by positivity), log_pow (z i), log_pow ((a i)^2)]
    push_cast
    ring
end Audit
#print axioms Audit.product_certificate
