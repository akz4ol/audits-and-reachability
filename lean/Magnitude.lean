import Realize
noncomputable section
namespace Audit
open Finset
lemma coord {r : ℕ} (v : Fin r → ℝ) (j : Fin r) : v j ^ 2 ≤ sq v :=
  single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
lemma axis_bound (a b : ℝ) (h : a^2+b^2 = 1) (x : ℝ) : |proj a b x| ≤ 1 := by
  have v : proj 1 0 x ^2 + proj 0 1 x ^2 = 1 := by
    have c := circle x x
    simp [proj,dot2] at c ⊢
    nlinarith
  rw [proj_lin a b x,abs_le]
  constructor <;> nlinarith [sq_nonneg (a-proj 1 0 x),sq_nonneg (b-proj 0 1 x),
    sq_nonneg (a+proj 1 0 x),sq_nonneg (b+proj 0 1 x)]
lemma edge_bound (a b : ℝ) (h : a^2+b^2 = 1) (s x : ℝ) (ys : List ℝ) (i : ℕ) :
    |edgeVal a b s x ys i| ≤ 2 := by
  induction ys generalizing x with
  | nil =>
    rw [edgeVal,abs_le]
    constructor <;> linarith [abs_le.mp (axis_bound a b h s),abs_le.mp (axis_bound a b h x)]
  | cons y ys ih =>
    rw [edgeVal]
    split
    · rw [abs_le]
      constructor <;> linarith [abs_le.mp (axis_bound a b h x),abs_le.mp (axis_bound a b h y)]
    · exact ih y
variable {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
omit [DecidableEq I] in
lemma vec_bound (u : ℝ) (x y : I → ℝ) (hu : |u| ≤ 2) (hx : ∀ i, |x i| ≤ 2)
    (hy : ∀ i, |y i| ≤ 2) (j : Fin (Dim I)) : |vec u x y j| ≤ 2 := by
  unfold vec
  rcases (Fintype.equivFin (Ax I)).symm j with a|i|i
  · exact hu
  · exact hx i
  · exact hy i
lemma matrix_bound (s : ℝ) (ys : List ℝ) (G : Finset E) (w : E → Fin (Dim I) → ℝ)
    (hw : ∀ e, sq (w e) ≤ 6) (τ : ℝ) (ht : 0 ≤ τ) (hu : τ ≤ 1/2)
    (j : Fin (Dim I)) (h : Token I E ys) : |matrix s ys G w τ j h| ≤ 2 := by
  rcases h with a|⟨i,n,b⟩|e
  · exact vec_bound 1 0 0 (by norm_num) (by simp) (by simp) j
  · simp only [matrix,piece]
    refine vec_bound 0 _ _ (by norm_num) ?_ ?_ j
    · intro c
      have v := abs_le.mp (edge_bound 1 0 (by norm_num) s s ys n)
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    · intro c
      have v := abs_le.mp (edge_bound 0 1 (by norm_num) s s ys n)
      rw [abs_le]; split_ifs <;> constructor <;> linarith
  · simp only [matrix]
    split
    · rw [abs_mul,abs_of_nonneg ht]
      have v : |w e j| ≤ 3 := by nlinarith [sq_abs (w e j),coord (w e) j,hw e]
      nlinarith [abs_nonneg (w e j)]
    · norm_num

lemma energy_bound {H : Type} {r m : ℕ} (v : Fin r → H → ℝ)
    (h : ∀ j i, |v j i| ≤ 2) {D : ℝ} (hd : 1 ≤ D) (i : Pad H m) :
    energy (padded (rounded D v)) i ≤ r*(2*D+1)^2 := by
  have nn : 0 ≤ D := by linarith
  have a (j : Fin r) : (padded (rounded D v) j i:ℝ)^2 ≤ (2*D+1)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    cases i with
    | inr => simp [padded]; linarith
    | inl i =>
      simp only [padded,Sum.elim_inl,rounded,abs_le]
      obtain ⟨l,u⟩ := abs_le.mp (h j i)
      constructor <;> nlinarith [Int.floor_le (D*v j i), Int.lt_floor_add_one (D*v j i)]
  simpa [energy] using sum_le_sum (s := univ) (fun j _ => a j)
