import Product
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

namespace Audit

/-- The grid algorithm, in units of the optimal arithmetic score.
'run' returns the vector of normalized contributions at the candidate
selected by each direction. Its product only has to beat the benchmark. -/
theorem search_certificate {q : ℕ} [NeZero q] (J : ℕ) (hJ : 0 < J)
    (a : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i) (norm : ∑ i, (a i)^2 = 1)
    (run : (Fin q → ℕ) → Fin q → ℝ)
    (solver : ∀ w : Fin q → ℕ, (∀ i, w i ≤ J) → (∃ i, w i = J) →
      (∀ i, 0 ≤ run w i) ∧
      (∏ i, ((a i)^2)^(w i ^ 2)) ≤ ∏ i, (run w i)^(w i ^ 2)) :
    ∃ w : Fin q → ℕ, (∀ i, w i ≤ J) ∧ (∃ i, w i = J) ∧
      1 - 4*(q:ℝ)/(J:ℝ)^2 ≤ ∑ i, run w i := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have top (i : Fin q) : a i ≤ a k := hk i (Finset.mem_univ _)
  have kp : 0 < a k := by
    by_contra! h
    have az : ∀ i, a i = 0 := fun i => le_antisymm ((top i).trans h) (ha i)
    simp [az] at norm
  have kl : a k ≤ 1 := by
    have l := Finset.single_le_sum (f := fun i => (a i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    rw [norm] at l
    nlinarith
  have jp : 0 < (J:ℝ) := by exact_mod_cast hJ
  let c := a k / (J:ℝ)
  have cp : 0 < c := div_pos kp jp
  have ck : c * (J:ℝ) = a k := div_mul_cancel₀ _ jp.ne'
  let w (i : Fin q) := ⌊a i / c⌋₊
  have le (i : Fin q) : c * (w i : ℝ) ≤ a i :=
    (le_div_iff₀' cp).mp (Nat.floor_le (div_nonneg (ha i) cp.le))
  have small (i : Fin q) : w i ≤ J := by
    have h := (mul_le_mul_iff_right₀ cp).mp ((le i).trans ((top i).trans ck.ge))
    exact_mod_cast h
  have full : ∃ i, w i = J := by
    refine ⟨k, ?_⟩
    have eq : a k / c = (J:ℝ) := (div_eq_iff cp.ne').mpr (by rw [mul_comm, ck])
    simp [w,eq]
  obtain ⟨nn,better⟩ := solver w small full
  refine ⟨w,small,full,?_⟩
  have rounded (i : Fin q) : 0 ≤ c * w i ∧ c * w i ≤ a i ∧
      a i - c * w i ≤ 1/(J:ℝ) := by
    refine ⟨by positivity,le i,?_⟩
    have r : a i / c < (w i : ℝ) + 1 := Nat.lt_floor_add_one _
    have s := (div_lt_iff₀ cp).mp r
    have h : c ≤ 1/(J:ℝ) := div_le_div_of_nonneg_right kl jp.le
    linarith
  have h := product_certificate a (run w) w c (1/(J:ℝ)) cp norm rounded nn better
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at h
  exact h
end Audit
#print axioms Audit.search_certificate
