import Audit

namespace Audit

lemma mass_neg (l : List ℝ) : mass (l.map Neg.neg) = mass l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mass] at ih ⊢; exact ih

lemma neg_sum_list (l : List ℝ) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma quad_neg (l : List ℝ) : quad (l.map Neg.neg) = quad l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, quad_cons, ih, neg_sum_list]
    ring

/-- Paired perturbations cancel all first-order terms. -/
lemma pair_bound (l : List ℝ) (small : mass l ≤ 1/2) :
  |expand l + expand (l.map Neg.neg) - 2 -
    (l.sum^2 - (l.map (fun x => x^2)).sum)| ≤ 4*mass l^3 := by
  have h := (tails l small).2.2
  have g := (tails (l.map Neg.neg) (by rwa [mass_neg])).2.2
  rw [mass_neg,quad_neg,neg_sum_list] at g
  rw [abs_le] at h g ⊢
  unfold quad at h g
  constructor <;> linarith

/-- For m distinct families, each entry of l j is a_hj/T. The entries in
d are the squared norms b_h/T, and t = 1/T. The identity 'diagonal' is
the column-row rearrangement matching the correction plan. -/
theorem corrected {r : ℕ} (l : Fin r → List ℝ) (d : List ℝ) (t A : ℝ)
    (ht : 0 ≤ t) (ha : A ≤ 1/2)
    (bound : ∀ j, mass (l j) ≤ A) (bd : mass d ≤ A)
    (diagonal : t*d.sum = ∑ j, ((l j).map (fun x => x^2)).sum) :
    |(∑ j, (expand (l j) + expand ((l j).map Neg.neg))) + t * expand d -
      (2*(r:ℝ)+t) - ∑ j, (l j).sum^2| ≤ 4*r*A^3 + 2*t*A^2 := by
  let err (j : Fin r) := expand (l j) + expand ((l j).map Neg.neg) - 2 -
    ((l j).sum^2 - ((l j).map (fun x => x^2)).sum)
  have absErr (j : Fin r) : |err j| ≤ 4*A^3 := by
    apply (pair_bound (l j) ((bound j).trans ha)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nn _) (bound j) 3) (by norm_num)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => absErr j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have se := (Finset.abs_sum_le_sum_abs _ _).trans s
  have ed := (tails d (bd.trans ha)).2.1
  have td := mul_le_mul_of_nonneg_left (ed.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nn _) bd 2) (by norm_num))) ht
  rw [abs_le] at se ed ⊢
  simp only [err, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
     Fintype.card_fin, nsmul_eq_mul] at se
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (expand d-1-d.sum)) ht
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (expand d-1-d.sum)) ht
  constructor <;> linarith
end Audit
#print axioms Audit.corrected
