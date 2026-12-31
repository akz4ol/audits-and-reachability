import Rows
import Grid
namespace Audit
noncomputable section
variable {H : Type} {r : ℕ} {T c A : ℝ}

lemma repeat_bound (ht : 0 < T) (hc : 0 < c) (ha : A ≤ 1/2)
    (a : Fin r → H → ℝ) (b : H → ℝ) (x : Row H)
    (bd : ∀ z ∈ x, (z.2:ℝ) < T+c)
    (rep : 1 ≤ (x.map fun z => (z.2:ℝ)).sum)
    (pos : ∀ j, mass (plan T c (a j) x) ≤ A)
    (neg : ∀ j, mass (plan T c (fun h => -a j h) x) ≤ A)
    (cor : mass (plan T c b x) ≤ A) :
    score T c a b x ≤ 2*r + 1/T - 2*r*c/((T+c)*T) + A/T + 2*(2*r+1/T)*A^2 := by
  have tail (l : List ℝ) (h : mass l ≤ A) : expand l ≤ 1+l.sum+2*A^2 := by
    have e := (abs_le.mp (tails l (h.trans ha)).2.1).2
    linarith [pow_le_pow_left₀ (mass_nn l) h 2]
  have pair (j : Fin r) :
      expand (plan T c (a j) x) + expand (plan T c (fun h => -a j h) x) ≤
      2 - 2*c/((T+c)*T) + 4*A^2 := by
    have l := loss ht hc (a j) x bd
    have k := mul_le_mul_of_nonneg_left rep (by positivity : 0 ≤ 2*c/((T+c)*T))
    linarith [tail _ (pos j), tail _ (neg j)]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have d := mul_le_mul_of_nonneg_left (show expand (plan T c b x) ≤ 1+A+2*A^2 by
    linarith [tail _ cor,sum_mass (plan T c b x)]) (by positivity : 0 ≤ 1/T)
  unfold score
  simp only [div_eq_mul_inv] at s d ⊢
  linarith

def column (T : ℝ) (a : H → ℝ) (x : Row H) := x.map fun z => a z.1/T
lemma flat (a : H → ℝ) (x : Row H) (hz : ∀ z ∈ x, z.2 = 0) :
    plan T c a x = column T a x := by
  apply List.map_congr_left
  intro z h
  simp [hz z h,delta]

lemma diagonal (a : Fin r → H → ℝ) (b : H → ℝ) (x : Row H)
    (hb : ∀ h, b h = ∑ j, (a j h)^2) :
    1/T * (column T b x).sum =
    ∑ j, ((column T (a j) x).map fun u => u^2).sum := by
  induction x with
  | nil => simp [column]
  | cons z x ih =>
    simp only [column,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add,ih,Finset.sum_add_distrib,hb]
    simp_rw [div_pow]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    ring

def normInt (a : Fin r → H → ℤ) (x : Row H) :=
  ∑ j, ((x.map fun z => a j z.1).sum)^2

lemma distinct_bound (ht : 0 < T) (ha : A ≤ 1/2)
    (a : Fin r → H → ℤ) (b : H → ℝ) (x : Row H)
    (hz : ∀ z ∈ x, z.2 = 0)
    (hb : ∀ h, b h = ∑ j, (a j h : ℝ)^2)
    (pos : ∀ j, mass (plan T c (fun h => (a j h : ℝ)) x) ≤ A)
    (cor : mass (plan T c b x) ≤ A) :
    |T^2*(score T c (fun j h => a j h) b x - (2*r+1/T)) - (normInt a x:ℝ)| ≤
      T^2*(4*r*A^3 + 2*(1/T)*A^2) := by
  simp only [score,flat _ x hz] at pos cor ⊢
  have h := corrected _ _ _ A (by positivity : 0 ≤ 1/T) ha pos cor
    (diagonal (fun j h => (a j h:ℝ)) b x hb)
  have neg (j : Fin r) : column T (fun h => -(a j h:ℝ)) x =
      (column T (fun h => (a j h:ℝ)) x).map Neg.neg := by
    simp [column, Function.comp_def,neg_div]
  have scale (j : Fin r) : T * (column T (fun h => (a j h:ℝ)) x).sum =
      ((x.map fun z => a j z.1).sum : ℤ) := by
    clear h pos cor hz neg
    induction x with
    | nil => simp [column]
    | cons z x ih =>
      simp only [column,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
      rw [mul_add,ih,mul_div_cancel₀ _ ht.ne']
  simp_rw [neg]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg T))
  have e (u : ℝ) : T^2*|u| = |T^2*u| := by rw [abs_mul,abs_of_nonneg (sq_nonneg T)]
  rw [e,mul_sub (T^2) _ (∑ j, (column T (fun h => (a j h:ℝ)) x).sum^2)] 
  simp only [normInt,Int.cast_sum,Int.cast_pow,Finset.mul_sum,← mul_pow,scale]
  exact le_rfl
  
