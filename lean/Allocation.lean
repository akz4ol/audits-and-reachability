import Rows
namespace Audit
variable {H : Type} [DecidableEq H]
def levels : List H → Row H
  | [] => []
  | a::xs => (a,xs.count a)::levels xs

@[simp] lemma levels_length (xs : List H) : (levels xs).length = xs.length := by
  induction xs <;> simp_all [levels]
lemma levels_lt (xs : List H) (z) (hz : z ∈ levels xs) : z.2 < xs.length := by
  induction xs with
  | nil => simp [levels] at hz
  | cons a xs ih =>
    simp only [levels,List.mem_cons] at hz
    rcases hz with rfl|h
    · exact Nat.lt_succ_of_le (List.count_le_length)
    · exact Nat.lt_succ_of_lt (ih h)
lemma zero_iff (xs : List H) : (∀ z ∈ levels xs, z.2 = 0) ↔ xs.Nodup := by
  induction xs with
  | nil => simp [levels]
  | cons a xs ih => simp only [levels,List.forall_mem_cons,ih,List.count_eq_zero,List.nodup_cons]
lemma repeated (xs : List H) (h : ¬xs.Nodup) :
    1 ≤ ((levels xs).map fun z => (z.2:ℝ)).sum := by
  rw [← zero_iff] at h
  push Not at h
  suffices ∀ l : Row H, (∃ z ∈ l, z.2 ≠ 0) → 1 ≤ (l.map fun z => (z.2:ℝ)).sum from
    this _ h
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rintro ⟨z,hz,ne⟩
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hz with rfl|e
    · have nn : 0 ≤ (l.map fun w => (w.2:ℝ)).sum := by
        apply List.sum_nonneg
        intro y hy
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
        positivity
      exact le_add_of_le_of_nonneg (by exact_mod_cast (show 1 ≤ z.2 by omega)) nn
    · exact le_add_of_nonneg_of_le (by positivity) (ih ⟨z,e,ne⟩)

noncomputable def draw (T c : ℝ) (u : H → ℝ) (xs : List H) :=
  ((levels xs).map fun z => (T+u z.1-z.2)/(T+c-z.2)).prod

lemma factor {T c : ℝ} (ht : 0 < T) (hc : 0 < c) (u : H → ℝ) (xs : List H)
    (fit : (xs.length:ℝ) ≤ T+c) :
    expand (plan T c u (levels xs)) = ((T+c)/T)^xs.length * draw T c u xs := by
  induction xs with
  | nil => simp [draw,levels,plan,expand]
  | cons a xs ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at fit
    specialize ih (by linarith)
    have h : (xs.count a:ℝ) ≤ xs.length := by exact_mod_cast List.count_le_length
    change (1+delta T c (u a) (xs.count a))* expand (plan T c u (levels xs)) =
      ((T+c)/T)^(xs.length+1)*((T+u a-xs.count a)/(T+c-xs.count a)*draw T c u xs)
    unfold delta
    rw [ih,← normalize T c _ _ ht hc (by linarith),pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
