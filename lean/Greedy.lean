import GridSearch
namespace Audit
open Finset
noncomputable section
variable {A : Type} [DecidableEq A]
-- Exchange proof on the selected and omitted levels. No division by a marginal.
theorem greedy_product (s t : Finset A) (m : A → ℝ) (nn : ∀ i, 0 ≤ m i)
    (size : s.card = t.card)
    (top : ∀ i ∈ t, ∀ j ∈ s, i ∉ s → j ∉ t → m i ≤ m j) :
    (∏ i ∈ t, m i) ≤ ∏ j ∈ s, m j := by
  have eq : (t \ s).card = (s \ t).card := by
    rw [card_sdiff,card_sdiff,inter_comm,size]
  let e := Fintype.equivOfCardEq (α := ↥(t \ s)) (β := ↥(s \ t)) (by simpa using eq)
  have h : (∏ i ∈ t \ s, m i) ≤ ∏ j ∈ s \ t, m j := by
    rw [← prod_attach,← prod_attach (s \ t)]
    apply le_trans _ (le_of_eq (Equiv.prod_comp e (fun j => m j.val)))
    apply prod_le_prod (fun i _ => nn _)
    intro i _
    have a := mem_sdiff.mp i.property
    have b := mem_sdiff.mp (e i).property
    exact top _ a.1 _ b.1 a.2 b.2
  have p := mul_le_mul_of_nonneg_right h (prod_nonneg (s := t ∩ s) (f := m) fun i _ => nn i)
  have combine (x y : Finset A) :
      (∏ i ∈ x \ y, m i) * (∏ i ∈ x ∩ y, m i) = ∏ i ∈ x, m i := by
    have dis : Disjoint (x \ y) (x ∩ y) := by simp [Finset.disjoint_left]; grind
    rw [← prod_union dis,show (x \ y) ∪ (x ∩ y) = x by ext; simp; tauto]
  rw [combine,inter_comm,combine] at p
  exact p

def ratio (N s l : ℕ) : ℝ := (↑(N-s-l):ℝ)/(N-l:ℕ)
lemma decreasing {N s l k : ℕ} (le : l ≤ k) (hk : k < N) :
    ratio N s k ≤ ratio N s l := by
  unfold ratio
  by_cases a : k ≤ N-s
  · have b : l ≤ N-s := by omega
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < N-k by omega))
      (by exact_mod_cast (show 0 < N-l by omega))]
    rw [Nat.cast_sub a,Nat.cast_sub b,Nat.cast_sub hk.le,Nat.cast_sub (le.trans hk.le)]
    have h : (↑(N-s):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N s
    have e : (l:ℝ) ≤ k := by exact_mod_cast le
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]
  · rw [show N-s-k = 0 by omega,Nat.cast_zero,zero_div]
    positivity

lemma prefix_feasible {H : Type} [DecidableEq H] (S : Finset (H × ℕ)) (N : H → ℕ)
    (m : H → ℕ → ℝ) (mon : ∀ h i j, i ≤ j → j < N h → m h j ≤ m h i)
    (legal : ∀ z ∈ S, z.2 < N z.1)
    (ordered : ∀ h i j, i < j → (h,j) ∈ S → (h,i) ∉ S → m h i < m h j) :
    ∀ h i j, i < j → (h,j) ∈ S → (h,i) ∈ S := by
  intro h i j lt mem
  by_contra ne
  exact (mon h i j lt.le (legal _ mem)).not_gt (ordered h i j lt mem ne)

-- A powered marginal factors over plans. The arithmetic normalization is constant in S.
def marginal {q : ℕ} (v : Fin q → A → ℝ) (w : Fin q → ℕ) (a : A) :=
  ∏ i, (v i a)^(w i ^ 2)
def values {q : ℕ} (p : Fin q → ℝ) (v : Fin q → A → ℝ) (s : Finset A) (i : Fin q) :=
  p i * ∏ a ∈ s, v i a

omit [DecidableEq A] in
lemma factor_grid {q : ℕ} (p : Fin q → ℝ) (v : Fin q → A → ℝ) (s : Finset A) (w : Fin q → ℕ) :
    (∏ i, (values p v s i)^(w i^2)) = (∏ i, (p i)^(w i^2)) * ∏ a ∈ s, marginal v w a := by
  simp only [values,marginal,mul_pow,prod_mul_distrib,← prod_pow]
  rw [prod_comm (s := s)]

theorem greedy_grid {q : ℕ} [NeZero q] (J : ℕ) (jp : 0 < J)
    (p : Fin q → ℝ) (v : Fin q → A → ℝ) (s : Finset A)
    (pn : ∀ i, 0 ≤ p i) (vn : ∀ i a, 0 ≤ v i a)
    (a : Fin q → ℝ) (an : ∀ i, 0 ≤ a i) (norm : ∑ i, (a i)^2 = 1)
    (ref : ∀ i, values p v s i = (a i)^2)
    (pick : (Fin q → ℕ) → Finset A) (size : ∀ w, (pick w).card = s.card)
    (top : ∀ w, ∀ i ∈ s, ∀ j ∈ pick w, i ∉ pick w → j ∉ s → marginal v w i ≤ marginal v w j) :
    ∃ w : Fin q → ℕ, (∀ i, w i ≤ J) ∧ (∃ i, w i = J) ∧
      1 - 4*(q:ℝ)/(J:ℝ)^2 ≤ ∑ i, values p v (pick w) i := by
  apply search_certificate J jp a an norm (fun w => values p v (pick w))
  intro w _ _
  constructor
  · exact fun i => mul_nonneg (pn i) (prod_nonneg fun j _ => vn i j)
  · simp_rw [← ref, factor_grid]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => pow_nonneg (pn i) _)
    exact greedy_product _ _ _ (fun j => prod_nonneg fun i _ => pow_nonneg (vn i j) _) (size w) (top w)
#print axioms greedy_grid
