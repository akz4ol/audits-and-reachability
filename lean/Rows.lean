import Cancellation
namespace Audit
noncomputable section
variable {H : Type} {r : ℕ}
abbrev Row (H : Type) := List (H × ℕ)
def delta (T c u : ℝ) (l : ℕ) := (u-c/(T+c)*l)/(T*(1-l/(T+c)))
def plan (T c : ℝ) (a : H → ℝ) (x : Row H) :=
  x.map fun z => delta T c (a z.1) z.2
def score (T c : ℝ) (a : Fin r → H → ℝ) (b : H → ℝ) (x : Row H) :=
  (∑ j, (expand (plan T c (a j) x) + expand (plan T c (fun h => -a j h) x))) +
  (1/T)*expand (plan T c b x)

lemma delta_bound {T c u P : ℝ} {l : ℕ} (ht : 0 < T) (hc : 0 < c)
    (hl : 2*(l:ℝ) ≤ T+c) (ha : |u| + l ≤ P) :
    |delta T c u l| ≤ 2*P/T := by
  have hn : 0 < T+c := by linarith
  have h : (l:ℝ)/(T+c) ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have y := mul_le_mul_of_nonneg_right (show c/(T+c) ≤ 1 from
    (div_le_one hn).mpr (by linarith)) (Nat.cast_nonneg (α := ℝ) l)
  have h₁ : |u-c/(T+c)*l| ≤ P := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ c/(T+c)*l by positivity)]
    linarith
  have hp : 0 ≤ P := (abs_nonneg _).trans (by linarith : |u| ≤ P)
  have hd : 0 < 1-(l:ℝ)/(T+c) := by linarith
  unfold delta
  rw [abs_div,abs_of_pos (mul_pos ht hd),div_le_div_iff₀ (mul_pos ht hd) ht]
  nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le,mul_nonneg (mul_nonneg ht.le hp)
    (show 0 ≤ 1/2-(l:ℝ)/(T+c) by linarith)]

lemma plan_mass {T c P : ℝ} (ht : 0 < T) (hc : 0 < c) (a : H → ℝ) (x : Row H)
    (bd : ∀ z ∈ x, 2*(z.2:ℝ) ≤ T+c ∧ |a z.1| + z.2 ≤ P) :
    mass (plan T c a x) ≤ x.length * (2*P/T) := by
  induction x with
  | nil => simp [mass,plan]
  | cons z x ih =>
    obtain ⟨h,k⟩ := bd z (by simp)
    specialize ih (fun w hw => bd w (by simp [hw]))
    change |delta T c (a z.1) z.2| + mass (plan T c a x) ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [delta_bound ht hc h k]

lemma loss {T c : ℝ} (ht : 0 < T) (hc : 0 < c) (a : H → ℝ) (x : Row H)
    (bd : ∀ z ∈ x, (z.2:ℝ) < T+c) :
    (plan T c a x).sum + (plan T c (fun h => -a h) x).sum ≤
      -(2*c/((T+c)*T)) * ((x.map fun z => (z.2:ℝ)).sum) := by
  induction x with
  | nil => simp [plan]
  | cons z x ih =>
    specialize ih (fun w hw => bd w (by simp [hw]))
    have hl := bd z (by simp)
    have hn : 0 < T+c := by linarith
    have hd : 0 < 1-(z.2:ℝ)/(T+c) := sub_pos.mpr ((div_lt_one hn).mpr hl)
    have h : delta T c (a z.1) z.2 + delta T c (-a z.1) z.2 ≤
        -(2*c/((T+c)*T)) * z.2 := by
      unfold delta
      have den : 0 < T+c-z.2 := by linarith
      field_simp
      nlinarith [mul_nonneg hc.le (sq_nonneg (z.2:ℝ))]
    simp only [plan,List.map_cons,List.sum_cons] at ih ⊢
    linarith

lemma sum_mass (x : List ℝ) : x.sum ≤ mass x := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih => exact add_le_add (le_abs_self a) ih
