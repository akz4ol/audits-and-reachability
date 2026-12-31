import HalfEdges
namespace Audit
noncomputable section
def par (n j : ℕ) : ℝ := ((j:ℝ)+1)/(2*(n+1))
def η (n : ℕ) : ℝ := 1/(8*((n:ℝ)+1)^2)
lemma eta_bounds (n : ℕ) : 0 < η n ∧ η n ≤ 1 := by
  unfold η
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
abbrev Lab (n : ℕ) := Fin (n+1) × Bool
def point {n : ℕ} (u : Lab n) := (par n u.1.val,u.2)
def arcList (n : ℕ) := (List.range (n+1)).map (par n)
lemma on_arc {n i : ℕ} (h : i ≤ n) : arc (par n i) := by
  unfold arc par
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    (by linarith [show (i:ℝ) ≤ n by exact_mod_cast h])⟩
lemma arc_ok (n : ℕ) : ∀ y ∈ arcList n, arc y := by
  intro y hy
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hy
  exact on_arc (Nat.le_of_lt_succ (List.mem_range.mp h))
lemma arc_sorted (n : ℕ) : (arcList n).Pairwise (· ≤ ·) := by
  rw [arcList,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j h
  unfold par
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j+1 by omega)) (by positivity)
lemma point_mem {n : ℕ} (u : Lab n) : (point u).1 ∈ arcList n :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr u.1.isLt,rfl⟩
lemma point_surj {n : ℕ} {t : ℝ × Bool} (h : t.1 ∈ arcList n) : ∃ u : Lab n, point u = t := by
  obtain ⟨j,hj,e⟩ := List.mem_map.mp h
  exact ⟨(⟨j,List.mem_range.mp hj⟩,t.2),Prod.ext e rfl⟩
lemma par_gap {n : ℕ} (i j : Fin (n+1)) (ne : i ≠ j) :
    1/(2*((n:ℝ)+1)) ≤ |par n i - par n j| := by
  unfold par
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*((n:ℝ)+1))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne ne with h|h
  · apply le_trans _ (neg_le_abs _)
    linarith [show (i.val:ℝ)+1 ≤ j.val by exact_mod_cast (show i.val+1 ≤ j.val from h)]
  · apply le_trans _ (le_abs_self _)
    linarith [show (j.val:ℝ)+1 ≤ i.val by exact_mod_cast (show j.val+1 ≤ i.val from h)]
def X {n : ℕ} (u : Lab n) := signedProj 1 0 (point u)
def Y {n : ℕ} (u : Lab n) := signedProj 0 1 (point u)
lemma unit {n : ℕ} (u : Lab n) : X u^2+Y u^2 = 1 := by
  have h := circle (par n u.1) (par n u.1)
  simp [dot2] at h
  unfold X Y signedProj
  split <;> simp [proj,point] <;> nlinarith
lemma label_le {n : ℕ} (u v : Lab n) : X u*X v+Y u*Y v ≤ 1 := by
  nlinarith [unit u,unit v,sq_nonneg (X u-X v),sq_nonneg (Y u-Y v)]
lemma label_strict {n : ℕ} (u v : Lab n) (h : u ≠ v) :
    X u*X v+Y u*Y v ≤ 1-η n := by
  have hx := arc_ok n _ (point_mem u)
  have hy := arc_ok n _ (point_mem v)
  change arc (par n u.1) at hx
  change arc (par n v.1) at hy
  have nn : 0 ≤ dot2 (par n u.1) (par n v.1) := by
    obtain ⟨a,b⟩ := hx
    obtain ⟨c,d⟩ := hy
    have aa : 0 ≤ 1-(par n u.1)^2 := by nlinarith
    have bb : 0 ≤ 1-(par n v.1)^2 := by nlinarith
    unfold dot2; positivity
  by_cases hs : u.2 = v.2
  · have sep := par_gap u.1 v.1 (fun eq => h (Prod.ext eq hs))
    have g := label_gap (by positivity) (by rw [abs_of_nonneg hx.1]; exact hx.2)
      (by rw [abs_of_nonneg hy.1]; exact hy.2) sep
    have k : dot2 (par n u.1) (par n v.1) ≤ 1-η n := by
      change 2*η n ≤ _ at g
      linarith [(eta_bounds n).1]
    by_cases a : v.2 = true <;> simpa [X,Y,signedProj,point,proj,dot2,hs,a] using k
  · have k : -dot2 (par n u.1) (par n v.1) ≤ 1-η n := by linarith [(eta_bounds n).2]
    by_cases a : u.2 = true
    · have b : v.2 ≠ true := fun b => hs (a.trans b.symm)
      simp [X,Y,signedProj,point,proj,dot2,a,b] at k ⊢
      linarith
    · have b : v.2 = true := by grind
      simp [X,Y,signedProj,point,proj,dot2,a,b] at k ⊢
      linarith
#print axioms label_strict
