import Imports
namespace Audit
lemma constants {m r P c T : ℝ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : 1 ≤ P)
    (hc : c = 1000*(r+1)*(m+1)^4*P^4) (ht : T = 2*m*c) :
    0 < c ∧ 0 < T ∧ 2*m ≤ T+c ∧
    m*(2*P/T) ≤ 1/2 ∧
    T^2*(4*r*(m*(2*P/T))^3+2*(1/T)*(m*(2*P/T))^2) < 1/4 ∧
    2*r+1/T - 2*r*c/((T+c)*T) + m*(2*P/T)/T + 2*(2*r+1/T)*(m*(2*P/T))^2 < 2*r+1/T := by
  have mp : 0 < m := by linarith
  have rp : 0 < r := by linarith
  have pp : 0 < P := by linarith
  let u := m*P
  have u1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le hm hp
  have u2 : u ≤ u^2 := by nlinarith
  have u3 : u^2 ≤ u^3 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr u1)]
  have u4 : u^3 ≤ u^4 := by nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ u) 3) (sub_nonneg.mpr u1)]
  have cl : 1000*(r+1)*u^4 ≤ c := by
    unfold u
    rw [hc,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ mp.le (by linarith) 4) (by positivity)) (by positivity)
  have rl := mul_le_mul_of_nonneg_left (show u^2 ≤ u^4 by linarith) rp.le
  have rm := mul_le_mul_of_nonneg_left u4 rp.le
  have ru := mul_nonneg rp.le (by positivity : 0 ≤ u^4)
  have cp : 0 < c := by linarith
  have ct : c ≤ T := by nlinarith
  have tp : 0 < T := by linarith
  have t1 : 1 ≤ T := by linarith
  have um : m ≤ u := by unfold u; nlinarith
  refine ⟨cp,tp,by linarith,?_,?_,?_⟩
  · field_simp
    unfold u at *
    linarith
  · field_simp
    unfold u at *
    linarith
  · have a : 1/T ≤ 1 := (div_le_one tp).mpr t1
    have b : c ≤ 2*r*c*T/(T+c) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ct cp.le,
        mul_le_mul_of_nonneg_right hr (mul_pos cp tp).le]
    have d : 2*u + 8*(2*r+1/T)*u^2 < c := by
      linarith [mul_le_mul_of_nonneg_right a (sq_nonneg u)]
    have e := d.trans_le b
    apply lt_of_mul_lt_mul_left _ (sq_nonneg T)
    unfold u at e
    rw [lt_div_iff₀ (by positivity)] at e
    field_simp at e ⊢
    linarith
