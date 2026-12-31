import Information
import GridSearch
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace SpaceBound
open Real
lemma rate_pos {p : ℝ} (h : 0 ≤ p) (u : p < 1/2) : 0 < rate p := by
  rcases h.eq_or_lt with e|hp
  · subst p; norm_num [rate,cost]
  have step (x : ℝ) (hx : 0 < x) (ne : 2*x ≠ 1) :
      -(x*log 2) - x*log x < 1/2 - x := by
    have t := log_lt_sub_one_of_pos (by positivity : 0 < (2*x)⁻¹)
      (by rw [Ne,inv_eq_one]; exact ne)
    rw [log_inv,log_mul (by norm_num) hx.ne'] at t
    have a := mul_lt_mul_of_pos_right t hx
    have b : (2*x)⁻¹*x = 1/2 := by field_simp
    linarith
  have lp : 0 < log 2 := log_pos (by norm_num)
  unfold rate cost
  field_simp
  linarith [step p hp (by linarith),step (1-p) (by linarith) (by linarith)]

theorem scale {n b d : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (large : 6*log 2 ≤ δ*log n)
    (slack : (2:ℝ)*b*d ≤ (n:ℝ)^(1-δ)) :
    ∃ l t : ℕ, 2*b+b*(d*2^l)+t ≤ n ∧
      δ/(8*log 2)*n*(2*b*d)*log n ≤ (↑(b*t*d*l) : ℝ) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have lp : 0 < log 2 := log_pos (by norm_num)
  let x := δ*log n/log 2
  have xl : 6 ≤ x := (le_div_iff₀ lp).mpr large
  let l := ⌊x⌋₊-2
  have fl := Nat.floor_le (show 0 ≤ x by linarith)
  have fu := Nat.lt_floor_add_one x
  have f6 : 6 ≤ ⌊x⌋₊ := Nat.le_floor xl
  have el : (l:ℝ)+2 = ⌊x⌋₊ := by unfold l; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ll : δ*log n ≤ 2*(l:ℝ)*log 2 := by
    rw [← div_le_iff₀ lp]
    change x ≤ _
    linarith
  have pow : (2:ℝ)^(l+2) ≤ (n:ℝ)^δ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow np]
    push_cast
    rw [el]
    exact (le_div_iff₀ lp).mp fl
  have prod := mul_le_mul slack pow (by positivity) (by positivity)
  rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one] at prod
  have lim : 2*b*d*2^(l+2) ≤ n := by exact_mod_cast prod
  rw [pow_add] at lim
  have a : b ≤ b*(d*2^l) := Nat.le_mul_of_pos_right _ (by positivity)
  have q : 2*b+b*(d*2^l) ≤ n/2 := by
    have h : 8*(b*(d*2^l)) ≤ n := by convert lim using 1; ring
    omega
  refine ⟨l,n-n/2,by omega,?_⟩
  have t : (n:ℝ) ≤ 2*↑(n-n/2) := by exact_mod_cast (show n ≤ 2*(n-n/2) by omega)
  push_cast
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ll (by positivity : 0 ≤ (n:ℝ)),
    mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (l:ℝ)*log 2)]
#print axioms scale
#print axioms rate_pos
