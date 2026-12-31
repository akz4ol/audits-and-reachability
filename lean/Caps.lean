import Grid
namespace Audit
noncomputable section
open Finset
def dot2 (x y : ℝ) := ((1-x^2)/(1+x^2))*((1-y^2)/(1+y^2)) +
  (2*x/(1+x^2))*(2*y/(1+y^2))

lemma circle (x y : ℝ) :
    1-dot2 x y = 2*(x-y)^2/((1+x^2)*(1+y^2)) := by
  unfold dot2
  field_simp
  ring

lemma label_gap {x y n : ℝ} (hn : 0 < n) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (sep : 1/(2*n) ≤ |x-y|) : 2*(1/(8*n^2)) ≤ 1-dot2 x y := by
  rw [circle]
  have u : 1+x^2 ≤ 5/4 := by nlinarith [sq_abs x,abs_nonneg x]
  have v : 1+y^2 ≤ 5/4 := by nlinarith [sq_abs y,abs_nonneg y]
  have z : (1+x^2)*(1+y^2) ≤ 2 :=
    (mul_le_mul u v (by positivity) (by positivity)).trans (by norm_num)
  have e := pow_le_pow_left₀ (by positivity) sep 2
  rw [sq_abs] at e
  field_simp at e ⊢
  nlinarith

variable {E : Type} {r : ℕ}
def dot (a b : Fin r → ℝ) := ∑ i, a i*b i
def sq (a : Fin r → ℝ) := ∑ i, (a i)^2
def total (J : Finset E) (w : E → Fin r → ℝ) (i : Fin r) := ∑ e ∈ J, w e i
lemma square_sum (J : Finset E) (f : E → ℝ) :
    (∑ e ∈ J, f e)^2 ≤ J.card * ∑ e ∈ J, (f e)^2 := by
  have h (x : E) : ∑ y ∈ J, 2*f x*f y ≤ ∑ y ∈ J, ((f x)^2+(f y)^2) :=
    sum_le_sum fun y _ => by nlinarith [sq_nonneg (f x-f y)]
  have k := sum_le_sum (s := J) fun x _ => h x
  simp only [← mul_sum, ← sum_mul, sum_add_distrib,sum_const,nsmul_eq_mul] at k
  linarith

lemma total_bound (J : Finset E) (w : E → Fin r → ℝ) (hw : ∀ e, sq (w e) ≤ 6) :
    sq (total J w) ≤ 6*(J.card:ℝ)^2 := by
  unfold sq total
  apply (sum_le_sum fun i _ => square_sum J (fun e => w e i)).trans
  rw [← mul_sum,sum_comm]
  have h := sum_le_sum (s := J) fun e _ => hw e
  rw [sum_const,nsmul_eq_mul] at h
  unfold sq at h
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) J.card)]

lemma expansion (J : Finset E) (z : Fin r → ℝ) (w : E → Fin r → ℝ) (τ : ℝ) :
    sq (fun i => z i + τ * total J w i) =
      sq z + 2*τ*(∑ e ∈ J, dot z (w e)) + τ^2 * sq (total J w) := by
  unfold sq dot total
  rw [sum_comm (s := J),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  ring

lemma cap_error (J : Finset E) (w : E → Fin r → ℝ) (hw : ∀ e, sq (w e) ≤ 6)
    {η n τ : ℝ} (hp : 0 < η) (hn : (J.card:ℝ) ≤ n)
    (ht : τ = η/(100*(n+1)^2)) : τ^2 * sq (total J w) < τ*η/10 := by
  have nn : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have tp : 0 < τ := by rw [ht]; positivity
  rw [pow_two,mul_assoc,mul_div_assoc]
  apply (mul_lt_mul_iff_right₀ tp).mpr
  rw [ht]
  apply (mul_le_mul_of_nonneg_left (total_bound J w hw) (by positivity : 0 ≤ η/(100*(n+1)^2))).trans_lt
  field_simp
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2]


theorem cap_yes (J : Finset E) (z : Fin r → ℝ) (w : E → Fin r → ℝ)
    (η τ : ℝ) (hits : ∀ e ∈ J, dot z (w e) = η) :
    sq z + 2*τ*η*J.card ≤ sq (fun i => z i + τ * total J w i) := by
  rw [expansion,sum_congr rfl hits,sum_const,nsmul_eq_mul]
  have nn : 0 ≤ sq (total J w) := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_nonneg (sq_nonneg τ) nn]

theorem cap_no (J : Finset E) (z : Fin r → ℝ) (w : E → Fin r → ℝ)
    (hw : ∀ e, sq (w e) ≤ 6) {η n τ C : ℝ} (hp : 0 < η) (hn : (J.card:ℝ) ≤ n)
    (ht : τ = η/(100*(n+1)^2)) (hit : E → Bool)
    (count : ((J.filter fun e => hit e).card:ℝ) ≤ C-1)
    (sep : ∀ e ∈ J, dot z (w e) ≤ if hit e then η else 0) :
    sq (fun i => z i + τ * total J w i) ≤ sq z + 2*τ*η*(C-1)+τ*η/10 := by
  have nn : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have tp : 0 < τ := by rw [ht]; positivity
  have h := sum_le_sum sep
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right count hp.le)
  rw [expansion]
  linarith [mul_le_mul_of_nonneg_left h' tp.le,cap_error J w hw hp hn ht]
#print axioms label_gap
#print axioms cap_yes
#print axioms cap_no
