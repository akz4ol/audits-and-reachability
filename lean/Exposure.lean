import Sorted
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Audit
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {q : ℕ}
abbrev LogItems (q : ℕ) (H : Type) := Fin q → H × ℕ → ℝ
def projected (v : LogItems q H) (T : Finset (H × ℕ)) (i : Fin q) := ∑ z ∈ T, v i z
def expValue (p : Fin q → ℝ) (v : LogItems q H) (T : Finset (H × ℕ)) :=
  ∑ i, p i * Real.exp (projected v T i)
def linearScore (v : LogItems q H) (d : Fin q → ℝ) (z : H × ℕ) := ∑ i, d i * v i z
def exposureSlope (p : Fin q → ℝ) (v : LogItems q H) (S : Finset (H × ℕ)) :=
  fun i => p i * Real.exp (projected v S i)

lemma linear_top (U S T : Finset (H × ℕ)) (hs : S ⊆ U) (m : H × ℕ → ℝ)
    (size : T.card = S.card) (ord : ∀ x ∈ T, ∀ y ∈ U, y ∉ T → m y ≤ m x) :
    ∑ x ∈ S, m x ≤ ∑ x ∈ T, m x := by
  have eq : (S \ T).card = (T \ S).card := by rw [card_sdiff,card_sdiff,inter_comm,size]
  let e := Fintype.equivOfCardEq (α := ↥(S \ T)) (β := ↥(T \ S)) (by simpa using eq)
  have h : ∑ i ∈ S \ T, m i ≤ ∑ j ∈ T \ S, m j := by
    rw [← sum_attach,← sum_attach (T \ S)]
    apply le_trans _ (le_of_eq (Equiv.sum_comp e (fun j => m j.val)))
    apply sum_le_sum
    intro i _
    obtain ⟨a,b⟩ := mem_sdiff.mp i.property
    exact ord _ (mem_sdiff.mp (e i).property).1 _ (hs a) b
  have a := sum_sdiff (f := m) (show S ∩ T ⊆ S from inter_subset_left)
  have b := sum_sdiff (f := m) (show T ∩ S ⊆ T from inter_subset_left)
  rw [show S \ (S ∩ T) = S \ T by ext; simp] at a
  rw [show T \ (T ∩ S) = T \ S by ext; simp,inter_comm] at b
  linarith

omit [DecidableEq H] in
lemma tangent_sum (S T : Finset (H × ℕ)) (p : Fin q → ℝ) (pn : ∀ i, 0 ≤ p i)
    (v : LogItems q H)
    (best : ∑ z ∈ S, linearScore v (exposureSlope p v S) z ≤ ∑ z ∈ T, linearScore v (exposureSlope p v S) z) :
    expValue p v S ≤ expValue p v T := by
  unfold linearScore at best
  rw [sum_comm,sum_comm (s := T)] at best
  simp only [← mul_sum,exposureSlope] at best
  have h (i : Fin q) : p i * exp (projected v S i) +
      p i * exp (projected v S i) * projected v T i ≤
      p i * exp (projected v T i) + p i * exp (projected v S i) * projected v S i := by
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (projected v T i-projected v S i))
      (mul_nonneg (pn i) (exp_pos (projected v S i)).le)
    rw [mul_assoc (p i) (exp _) (exp _),← exp_add,show projected v S i + (projected v T i - projected v S i) = projected v T i by ring] at a
    linarith
  have total := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_add_distrib,projected] at total
  unfold expValue projected
  simp only [projected] at best
  linarith

theorem exact_candidate (U S : Finset (H × ℕ)) (hs : S ⊆ U)
    (p : Fin q → ℝ) (pn : ∀ i, 0 ≤ p i) (v : LogItems q H)
    (D : Finset (Fin q → ℝ))
    (cover : ∀ d : Fin q → ℝ, ∃ w ∈ D, ∀ x ∈ U, ∀ y ∈ U,
      linearScore v w x ≤ linearScore v w y → linearScore v d x ≤ linearScore v d y)
    (trueValue : Finset (H × ℕ) → ℝ) (δ : ℝ)
    (gap : ∀ T ⊆ U, T.card = S.card → trueValue T < trueValue S →
      trueValue T + δ ≤ trueValue S)
    (err : ∀ T ⊆ U, T.card = S.card → |trueValue T - expValue p v T| < δ/2) :
    ∃ w ∈ D, trueValue S ≤ trueValue (takeTop (linearScore v w) U S.card) := by
  obtain ⟨w,hw,ok⟩ := cover (exposureSlope p v S)
  let T := takeTop (linearScore v w) U S.card
  obtain ⟨sub,sz,ord⟩ := take_spec (linearScore v w) U S.card (card_le_card hs)
  have win := tangent_sum S T p pn v (linear_top U S T hs _ sz
    (fun x hx y hy hn => ok y hy x (sub hx) (ord x hx y hy hn).1))
  refine ⟨w,hw,?_⟩
  by_contra! bad
  have a := (abs_lt.mp (err S hs rfl)).2
  have b := (abs_lt.mp (err T sub sz)).1
  have c := gap T sub sz bad
  linarith
#print axioms exact_candidate
