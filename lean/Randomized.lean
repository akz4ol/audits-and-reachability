import Information
import Dyadic
namespace SpaceBound
open Classical
variable {b t d l p B : ℕ} {Ω : Type} [Fintype Ω]

theorem positions (fit : d * 2^l ≤ p) (pp : 0 < p)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (m : Ω → Family b t d l → Msg B)
    (read : Ω → Msg B → Cells b t d × Fin p → Bool)
    (err : ∀ x a, ∑ s, w s * bit (read s (m s x) a !=
      decide (access p x (a.1,a.2.val))) ≤ ε) :
    rate ε * ↑(b*t*d*l) ≤ (B : ℝ) := by
  let q (x : Family b t d l) (i : Cells b t d × Fin l) : Cells b t d × Fin p :=
    (i.1,⟨(ask p x i).2,by simp only [ask]; omega⟩)
  let truth (x : Family b t d l) (a : Cells b t d × Fin p) :=
    decide (access p x (a.1,a.2.val))
  have n : Fintype.card (Family b t d l) = 2 ^ Fintype.card (Cells b t d × Fin l) := by
    simp [Family,Cells,← pow_mul,Nat.mul_comm l]
  have sep (x y : Family b t d l) (ne : x ≠ y) :
      ∃ i, q x i = q y i ∧ truth x (q x i) ≠ truth y (q y i) := by
    obtain ⟨i,h,k⟩ := distinguish fit x y ne
    refine ⟨i,Prod.ext rfl (Fin.ext (congrArg Prod.snd h)),?_⟩
    change decide (access p x (ask p x i)) ≠ decide (access p y (ask p y i))
    simpa using k
  simpa [Cells] using queryBound ε hp hu w wp hw n q truth sep m read err

theorem optional {I : Type} [Fintype I] [DecidableEq I]
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (m : Ω → (I → Bool) → Msg B) (read : Ω → Msg B → I → Bool)
    (err : ∀ x a, ∑ s, w s * bit (read s (m s x) a != x a) ≤ ε) :
    rate ε * Fintype.card I ≤ (B : ℝ) := by
  apply queryBound ε hp hu w wp hw (by simp) (fun _ i => i) (fun x a => x a) _ m read err
  intro x y ne
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact ⟨i,rfl,h⟩
#print axioms positions
#print axioms optional
