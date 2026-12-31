import Grid
import Threshold
open Finset Real
noncomputable section
namespace SpaceBound
variable {X I Ω Q : Type} [Fintype X] [Fintype I] [Fintype Ω] {B : ℕ}
abbrev Msg (B : ℕ) := Fin B → Bool
def cost (p : ℝ) := p * log p + (1-p) * log (1-p)
def rate (p : ℝ) := 1 + cost p / log 2
def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def bit (b : Bool) : ℝ := if b then 1 else 0

lemma fixed (p : ℝ) (hp : 0 < p) (hu : p < 1/2)
    (n : Fintype.card X = 2^Fintype.card I)
    (e : X → I → Bool) (m : X → Msg B)
    (inj : Function.Injective fun x => (m x,e x)) :
    (∑ x, ∑ i, log (coin p (e x i))) ≤
      (Fintype.card X : ℝ) * ((B:ℝ) * log 2 - Fintype.card I * log 2) := by
  classical
  let f (z : Msg B × (I → Bool)) := ∏ i, coin p (z.2 i)
  let g (x : X) := (m x,e x)
  have pos (b : Bool) : 0 < coin p b := by cases b <;> simp [coin] <;> linarith
  have fp (z) : 0 < f z := prod_pos fun i _ => pos _
  have mass : ∑ x, f (g x) ≤ (2:ℝ)^B := by
    rw [← sum_image (show Set.InjOn g ↑(univ : Finset X) from inj.injOn)]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => (fp z).le)).trans
    have one : (∑ y : I → Bool, ∏ i, coin p (y i)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => coin p b)]
      simp [coin]
    rw [Fintype.sum_prod_type]
    simp [f, one, Msg]
  let c := (2:ℝ)^B / 2^Fintype.card I
  have cp : 0 < c := by unfold c; positivity
  have eq : log c = (B:ℝ)*log 2 - Fintype.card I * log 2 := by
    unfold c
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
  have h (x : X) : (∑ i, log (coin p (e x i))) ≤ log c + (f (g x)/c - 1) := by
    have a := log_le_sub_one_of_pos (div_pos (fp (g x)) cp)
    rw [log_div (fp _).ne' cp.ne'] at a
    have l : log (f (g x)) = ∑ i, log (coin p (e x i)) :=
      log_prod (fun i _ => (pos (e x i)).ne')
    rw [l] at a
    linarith
  apply (sum_le_sum (fun x _ => h x)).trans
  rw [sum_add_distrib,sum_sub_distrib,show (∑ x, f (g x)/c) = (∑ x, f (g x))/c by simp only [div_eq_mul_inv, sum_mul],sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,eq,mul_one]
  apply add_le_of_nonpos_right
  apply sub_nonpos.mpr
  rw [div_le_iff₀ cp,n]
  push_cast
  unfold c
  rwa [mul_div_cancel₀ _ (by positivity)]

lemma avg (w : Ω → ℝ) (hw : ∑ s, w s = 1)
    (p : ℝ) (hp : 0 < p) (hu : p < 1/2) (b : Ω → Bool)
    (err : ∑ s, w s * bit (b s) ≤ p) :
    cost p ≤ ∑ s, w s * log (coin p (b s)) := by
  have id (s : Ω) : w s * log (coin p (b s)) =
      w s * log (1-p) + w s * bit (b s) * (log p - log (1-p)) := by
    cases h : b s <;> simp [bit,coin]; ring
  simp_rw [id]
  rw [sum_add_distrib,← sum_mul,← sum_mul,hw]
  have h := log_le_log hp (show p ≤ 1-p by linarith)
  unfold cost
  nlinarith [mul_nonneg (sub_nonneg.mpr err) (sub_nonneg.mpr h)]

theorem information (p : ℝ) (hp : 0 ≤ p) (hu : p < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (n : Fintype.card X = 2^Fintype.card I)
    (e : Ω → X → I → Bool) (m : Ω → X → Msg B)
    (inj : ∀ s, Function.Injective fun x => (m s x,e s x))
    (err : ∀ x i, ∑ s, w s * bit (e s x i) ≤ p) :
    rate p * Fintype.card I ≤ (B : ℝ) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    obtain ⟨s⟩ : Nonempty Ω := by
      by_contra! hem
      simp at hw
    have good (x : X) (i : I) : e s x i = false := by
      have a := (single_le_sum (f := fun t => w t * bit (e t x i))
        (fun t _ => mul_nonneg (wp t).le (by unfold bit; split <;> norm_num))
        (mem_univ s)).trans (err x i)
      cases he : e s x i
      · rfl
      · simp [bit,he] at a
        exact ((wp s).not_ge a).elim
    have mi : Function.Injective (m s) := by
      intro x y he
      exact inj s (Prod.ext he (funext fun i => (good x i).trans (good y i).symm))
    have a := Fintype.card_le_of_injective _ mi
    simp [n,Msg] at a
    have b : Fintype.card I ≤ B := by
      by_contra! hb
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hb).not_ge a
    simpa [rate,cost] using (show (Fintype.card I : ℝ) ≤ B by exact_mod_cast b)
  have low := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    sum_le_sum (s := (univ : Finset I)) (fun i _ => avg w hw p h hu (fun s => e s x i) (err x i)))
  have high := sum_le_sum (s := univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (fixed p h hu n (e s) (m s) (inj s)) (wp s).le)
  rw [← sum_mul,hw,one_mul] at high
  simp only [sum_const, card_univ, nsmul_eq_mul] at low
  simp_rw [mul_sum] at high
  rw [sum_comm] at high
  have mid := low.trans (by
    refine le_trans ?_ high
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    rw [sum_comm])
  have xp : 0 < (Fintype.card X : ℝ) := by rw [n]; positivity
  have a := le_of_mul_le_mul_left mid xp
  have lp : 0 < log 2 := log_pos (by norm_num)
  unfold rate
  field_simp
  linarith

theorem queryBound (p : ℝ) (hp : 0 ≤ p) (hu : p < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (n : Fintype.card X = 2^Fintype.card I)
    (q : X → I → Q) (truth : X → Q → Bool)
    (sep : ∀ x y, x ≠ y → ∃ i, q x i = q y i ∧ truth x (q x i) ≠ truth y (q y i))
    (m : Ω → X → Msg B) (read : Ω → Msg B → Q → Bool)
    (err : ∀ x a, ∑ s, w s * bit (read s (m s x) a != truth x a) ≤ p) :
    rate p * Fintype.card I ≤ (B : ℝ) := by
  apply information p hp hu w wp hw n (fun s x i =>
    read s (m s x) (q x i) != truth x (q x i)) m _ (fun x i => err x (q x i))
  intro s x y eq
  by_contra ne
  obtain ⟨i,hi,hn⟩ := sep x y ne
  have a : m s x = m s y := congrArg Prod.fst eq
  have b := congrFun (congrArg Prod.snd eq) i
  change (read s (m s x) (q x i) != truth x (q x i)) =
    (read s (m s y) (q y i) != truth y (q y i)) at b
  rw [a,hi] at b
  rw [hi] at hn
  cases read s (m s y) (q y i) <;> simp_all
