import Colored
namespace Audit
open Finset
noncomputable section
variable {k n : ℕ}
def tau (G : Finset (Link k n)) := η n/(100*((G.card:ℝ)+1)^2)
def precision (G : Finset (Link k n)) (r m : ℕ) :=
  10000*((r:ℝ)+1)*(m+1)^2*((G.card:ℝ)+1)^2/(η n)^2
def high (G : Finset (Link k n)) := (k:ℝ)+1+2*tau G*η n*Fintype.card (Pair k)
def low (G : Finset (Link k n)) := (k:ℝ)+1+2*tau G*η n*((Fintype.card (Pair k):ℝ)-1)+tau G*η n/10

lemma tau_small (G : Finset (Link k n)) :
    0 < tau G ∧ tau G ≤ 1/2 ∧ 2*tau G*G.card ≤ 1/2 := by
  obtain ⟨p,q⟩ := eta_bounds n
  have h := Nat.cast_nonneg (α := ℝ) G.card
  unfold tau
  refine ⟨by positivity,?_,?_⟩ <;> field_simp <;> nlinarith

lemma downward (G J : Finset (Link k n)) (sub : J ⊆ G) :
    -(1/2) ≤ anc (fun j => tau G * total J cap j) := by
  have eq : anc (fun j => tau G * total J cap j) = tau G * (∑ e ∈ J, anc (cap e)) := rfl
  rw [eq]
  have a (e : Link k n) : anc (cap e) = η n-2 := by simp [cap]
  simp_rw [a,sum_const,nsmul_eq_mul]
  obtain ⟨tp,_,u⟩ := tau_small G
  have c : (J.card:ℝ) ≤ G.card := by exact_mod_cast card_le_card sub
  linarith [mul_le_mul_of_nonneg_left c tp.le,
    mul_nonneg (mul_nonneg tp.le (Nat.cast_nonneg (α := ℝ) J.card)) (eta_bounds n).1.le]

lemma precision_ok (G : Finset (Link k n)) (r m : ℕ) :
    1 ≤ precision G r m ∧
    100*(r:ℝ)*m^2 < precision G r m*(high G-low G) ∧
    1 ≤ ⌈precision G r m^2*(high G+low G)/2⌉ := by
  obtain ⟨p,q⟩ := eta_bounds n
  have u : 1 ≤ ((m:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have v : 1 ≤ ((G.card:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) G.card]
  have hd : 1 ≤ precision G r m := by
    rw [precision,le_div_iff₀ (by positivity)]
    have e := one_le_mul_of_one_le_of_one_le (show 1 ≤ (10000:ℝ)*(r+1) by
      linarith [Nat.cast_nonneg (α := ℝ) r]) u
    nlinarith [one_le_mul_of_one_le_of_one_le e v]
  refine ⟨hd,?_,?_⟩
  · have gap : high G - low G = 19/10*tau G*η n := by unfold high low; ring
    rw [gap,precision,tau]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) r,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg (m:ℝ))]
  · obtain ⟨tp,tu,_⟩ := tau_small G
    have h : 0 < high G+low G := by
      unfold high low
      nlinarith [Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg (mul_nonneg tp.le p.le) (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pair k)))]
    have e : 0 < precision G r m := by linarith
    have a : 0 < precision G r m^2*(high G+low G)/2 := by positivity
    change (0:ℤ) < ⌈precision G r m^2*(high G+low G)/2⌉
    rw [Int.lt_ceil,Int.cast_zero]
    exact a
#print axioms precision_ok
