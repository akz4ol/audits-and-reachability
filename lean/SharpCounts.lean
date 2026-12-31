import Sharp
namespace Audit
open Real
theorem sharp_counts (J : ℕ) (hj : 2 ≤ J) :
    let N := 64*J^3
    let l : ℝ := 1/2-1/(2*(J:ℝ))
    let a := (l+1/2)/2
    let L : ℝ := 1-1/(16*(J:ℝ)^2)
    (∀ x ∈ [a,1-a,L*l,L*(1-l),L*(1/2),L*(1-1/2)],
      ∃ u : ℕ, u ≤ N ∧ (u:ℝ)/N = x) ∧
    (a+(1-a))/2 = 1/2 ∧ (L*l+L*(1-l))/2 = L/2 ∧
    (L*(1/2)+L*(1-1/2))/2 = L/2 ∧
    1-(L/2)/(1/2) = 1/(16*(J:ℝ)^2) ∧ 0 < L ∧ L < 1 := by
  intro N l a L
  have h : (2:ℝ) ≤ J := by exact_mod_cast hj
  have jp : 0 < (J:ℝ) := by linarith
  have np : 0 < (N:ℝ) := by unfold N; positivity
  have lo : 0 < l := by unfold l; field_simp; linarith
  have hi : l < 1/2 := by unfold l; linarith [show 0 < 1/(2*(J:ℝ)) by positivity]
  have lp : 0 < L := by unfold L; field_simp; nlinarith
  have lu : L < 1 := by unfold L; linarith [show 0 < 1/(16*(J:ℝ)^2) by positivity]
  have realize (x : ℝ) (z : ℤ) (hz : (z:ℝ) = x*N) (hx : 0 ≤ x) (hu : x ≤ 1) :
      ∃ u : ℕ, u ≤ N ∧ (u:ℝ)/N = x := by
    have zn : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by rw [hz]; positivity)
    have zu : z ≤ (N:ℤ) := by
      exact_mod_cast (show (z:ℝ) ≤ N by rw [hz]; exact mul_le_of_le_one_left np.le hu)
    refine ⟨z.toNat,by omega,?_⟩
    rw [div_eq_iff np.ne',← hz,← Int.cast_natCast,Int.toNat_of_nonneg zn]
  have ai : 0 ≤ a := by unfold a; linarith
  have au : a ≤ 1 := by unfold a; linarith
  refine ⟨?_,by ring,by ring,by ring,by unfold L; ring,lp,lu⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · apply realize _ (32*(J:ℤ)^3-16*(J:ℤ)^2) _ ai au
    unfold a l N; push_cast; field_simp; ring
  · apply realize _ (32*(J:ℤ)^3+16*(J:ℤ)^2) _ (by linarith) (by linarith)
    unfold a l N; push_cast; field_simp; ring
  · apply realize _ (2*(16*(J:ℤ)^2-1)*(J-1)) _ (by positivity)
      (mul_le_one₀ lu.le lo.le (by linarith))
    unfold L l N; push_cast; field_simp; ring
  · apply realize _ (2*(16*(J:ℤ)^2-1)*(J+1)) _ (mul_nonneg lp.le (by linarith))
      (mul_le_one₀ lu.le (by linarith) (by linarith))
    unfold L l N; push_cast; field_simp; ring
  · apply realize _ (2*(J:ℤ)*(16*(J:ℤ)^2-1)) _ (by positivity) (by linarith)
    unfold L N; push_cast; field_simp; ring
  · apply realize _ (2*(J:ℤ)*(16*(J:ℤ)^2-1)) _ (by linarith) (by linarith)
    unfold L N; push_cast; field_simp; ring
#print axioms sharp_counts
