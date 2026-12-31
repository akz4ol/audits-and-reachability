import Reduction
namespace Audit
variable {H : Type} [DecidableEq H] [Fintype H]
lemma choose_step {u n k : ℕ} (ku : k ≤ u) (kn : k < n) :
    ((u.choose (k+1):ℝ) / n.choose (k+1)) =
    ((u:ℝ)-k)/(n-k) * ((u.choose k:ℝ)/n.choose k) := by
  have step (v : ℕ) (h : k ≤ v) :
      (v.choose (k+1):ℝ) = v.choose k * ((v:ℝ)-k)/(k+1) := by
    rw [eq_div_iff (by positivity),← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq v k
  rw [step u ku,step n kn.le]
  have z : (0:ℝ) < n-k := sub_pos.mpr (by exact_mod_cast kn)
  have y : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos kn.le
  field_simp

theorem hypergeom (T c : ℝ) (u : H → ℝ) (n : ℕ) (U : H → ℕ)
    (hn : T+c = n) (hu : ∀ h, T+u h = U h) (xs : List H)
    (fit : xs.length ≤ n) (enough : ∀ h, xs.length ≤ U h) :
    draw T c u xs = ∏ h, ((U h).choose (xs.count h):ℝ)/n.choose (xs.count h) := by
  induction xs with
  | nil => simp [draw,levels]
  | cons a xs ih =>
    have ka : xs.count a < n := lt_of_le_of_lt List.count_le_length fit
    have ku : xs.count a ≤ U a := List.count_le_length.trans (Nat.le_of_succ_le (enough a))
    specialize ih (Nat.le_of_succ_le fit) (fun h => Nat.le_of_succ_le (enough h))
    change (T+u a-xs.count a)/(T+c-xs.count a)*draw T c u xs = _
    rw [ih,hu,hn]
    let f (h : H) := if h = a then ((U a:ℝ)-xs.count a)/(n-xs.count a) else 1
    have eq : (∏ h, f h) = ((U a:ℝ)-xs.count a)/(n-xs.count a) := by simp [f]
    rw [← eq,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro h _
    by_cases e : h = a
    · subst h
      simp only [f,if_true,List.count_cons_self]
      exact (choose_step ku ka).symm
    · simp [f,e,Ne.symm e]
#print axioms hypergeom
