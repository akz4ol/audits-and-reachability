import Padding
import Rounding
import Binomial
namespace Audit
open Finset
variable {H : Type} [Fintype H] [DecidableEq H] {m r : ℕ}
noncomputable section
def energy (a : Fin r → H → ℤ) (h : H) := ∑ j, (a j h:ℝ)^2
omit [Fintype H] [DecidableEq H] in
lemma boxes (a : Fin r → H → ℤ) (L : ℝ) (bound : ∀ h, energy a h ≤ L) :
    (∀ j h, |(a j h:ℝ)| + m ≤ (m:ℝ)+1+L) ∧
    (∀ h, |energy a h| + m ≤ (m:ℝ)+1+L) := by
  constructor
  · intro j h
    have u : (a j h:ℝ)^2 ≤ energy a h := single_le_sum
      (f := fun i => (a i h:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [← sq_abs] at u
    nlinarith [bound h,sq_nonneg (|(a j h:ℝ)|-1)]
  · intro h
    have en : 0 ≤ energy a h := sum_nonneg (fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg en]
    linarith [bound h]

-- Transfer any bounded yes/no Euclidean separation through the integer and audit stages.
theorem transfer (card : Fintype.card H = m) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (source : Prop) (v : Fin r → H → ℝ) (bd : ∀ j h, |v j h| ≤ 2)
    (D U Y : ℝ) (hd : 1 ≤ D) (gap : 100*r*(m:ℝ)^2 < D*(Y-U))
    (yes : source → ∃ xs : List H, xs.Nodup ∧ Y ≤ realValue v xs)
    (no : ¬source → ∀ xs : List H, xs.Nodup → realValue v xs ≤ U)
    (hk : 1 ≤ ⌈D^2*(Y+U)/2⌉)
    (L : ℝ) (hl : 0 ≤ L) (bound : ∀ h : Pad H m, energy (padded (rounded D v)) h ≤ L) :
    let P := (m:ℝ)+1+L
    let c := 1000*(r+1)*((m:ℝ)+1)^4*P^4
    let T := 2*(m:ℝ)*c
    let Z := 2*(r:ℝ)+1/T
    let K := ⌈D^2*(Y+U)/2⌉
    let a : Fin r → Pad H m → ℤ := padded (rounded D v)
    let β := (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m)
    source ↔ ∃ ys : List (Pad H m), ys.length = m ∧ β ≤ risk T c a (energy a) ys := by
  have he (xs : List H) (h : xs.Nodup) :=
    rounding hd (Nat.cast_nonneg m) gap v bd xs (by exact_mod_cast h.length_le_card.trans card.le)
  obtain ⟨ba,bb⟩ := boxes (m := m) (padded (m := m) (rounded D v)) L bound
  apply Iff.trans _ (subset_to_risk card hm hr (P := (m:ℝ)+1+L) (by linarith)
    rfl rfl (rounded D v) _ (fun _ => rfl) ba bb _ hk)
  constructor
  · intro s
    obtain ⟨xs,h,y⟩ := yes s
    exact ⟨xs,h,(he xs h).1 y⟩
  · rintro ⟨xs,h,y⟩
    by_contra n
    exact ((he xs h).2 (no n xs h)).not_ge y
#print axioms transfer
