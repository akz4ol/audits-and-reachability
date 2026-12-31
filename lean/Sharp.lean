import GridSearch
namespace Audit
open Real
noncomputable section
def logScore (t x : ℝ) := t*log x+(1-t)*log (1-x)

lemma tangent (x y L : ℝ) (hx : 0 < x) (hy : 0 < y) (hl : 0 < L) :
    x*(log y-log x-log L) ≤ 2*(x*√(y/(x*L))-x) := by
  have h : 0 < y/(x*L) := by positivity
  have a := log_le_sub_one_of_pos (sqrt_pos.mpr h)
  rw [log_sqrt h.le,log_div hy.ne' (by positivity),log_mul hx.ne' hl.ne'] at a
  nlinarith [mul_le_mul_of_nonneg_left a hx.le]

lemma sharp_core (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ux : x < 1) (uy : y < 1)
    (ne : x ≠ y) (ns : x+y ≠ 1) :
    logScore x y < logScore x x + log (1-(x-y)^2) := by
  let L := 1-(x-y)^2
  have hl : 0 < L := by unfold L; nlinarith [mul_pos (show 0 < 1-x+y by linarith) (show 0 < 1+x-y by linarith)]
  have ax := sub_pos.mpr ux
  have ay := sub_pos.mpr uy
  let u := x*√(y/(x*L))
  let v := (1-x)*√((1-y)/((1-x)*L))
  have a : u^2*L = x*y := by unfold u; rw [mul_pow,sq_sqrt (by positivity)]; field_simp
  have b : v^2*L = (1-x)*(1-y) := by unfold v; rw [mul_pow,sq_sqrt (by positivity)]; field_simp
  have c : x*(1-x) ≠ y*(1-y) := by
    have p := mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ns)
    intro e
    apply p
    linarith
  have d : 2*u*v*L < x*(1-x)+y*(1-y) := by
    have eq : (2*u*v*L)^2 = 4*(x*(1-x))*(y*(1-y)) := by
      rw [show (2*u*v*L)^2 = 4*(u^2*L)*(v^2*L) by ring,a,b]; ring
    by_contra! bad
    have w := pow_le_pow_left₀ (add_nonneg (mul_pos hx ax).le (mul_pos hy ay).le) bad 2
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr c)]
  have w : u+v < 1 := by
    have z : (u+v)^2*L < L := by linarith [show L = 1-(x-y)^2 from rfl]
    have zz : (u+v)^2 < 1 := (mul_lt_mul_iff_left₀ hl).mp (by simpa using z)
    nlinarith
  have h := tangent x y L hx hy hl
  have g := tangent (1-x) (1-y) L ax ay hl
  unfold logScore
  change x*log y + (1-x)*log (1-y) < x*log x + (1-x)*log (1-x) + log L
  unfold u v at w
  linarith

lemma beyond (t x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ux : x < 1) (uy : y < 1)
    (side : (t ≤ x ∧ x < y) ∨ (y < x ∧ x ≤ t)) (ns : x+y ≠ 1) :
    logScore t y < logScore t x + log (1-(x-y)^2) := by
  have h := sharp_core x y hx hy ux uy (by rcases side with h|h <;> linarith) ns
  unfold logScore at *
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · have c := log_le_log hx b.le
    have d := log_le_log (sub_pos.mpr uy) (sub_le_sub_left b.le 1)
    linarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr d)]
  · have c := log_le_log hy a.le
    have d := log_le_log (sub_pos.mpr ux) (sub_le_sub_left a.le 1)
    linarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]

theorem grid_miss (J i j : ℕ) (hj : 2 ≤ J) (top : max i j = J) :
    let t := (i:ℝ)^2/(i^2+(j:ℝ)^2)
    let l := 1/2-1/(2*(J:ℝ))
    let a := (l+1/2)/2
    let L := 1-1/(16*(J:ℝ)^2)
    logScore t a < logScore t l + log L ∨ logScore t a < logScore t (1/2) + log L := by
  intro t l a L
  have h : (2:ℝ) ≤ J := by exact_mod_cast hj
  have jp : 0 < (J:ℝ) := by linarith
  have ll : 0 < l := by unfold l; field_simp; linarith
  have lu : l < 1/2 := by unfold l; linarith [show 0 < 1/(2*(J:ℝ)) by positivity]
  have al : l < a := by unfold a; linarith
  have au : a < 1/2 := by unfold a; linarith
  have pos : 0 < (i:ℝ)^2+(j:ℝ)^2 := by
    have u : (0 < i ∨ 0 < j) := by omega
    rcases u with u|u <;> positivity
  by_cases e : i < j
  · have jj : j = J := by omega
    have ij : (i:ℝ)+1 ≤ J := by exact_mod_cast (show i+1 ≤ J by omega)
    have ti : t ≤ l := by
      unfold t l
      rw [div_le_iff₀ pos,jj]
      have z : (i:ℝ)^2 ≤ ((J:ℝ)-1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right z (by linarith : 0 ≤ (J:ℝ)+1)]
    left
    rw [show L = 1-(l-a)^2 by unfold L a l; field_simp; ring]
    exact beyond t l a ll (by linarith) (by linarith) (by linarith) (.inl ⟨ti,al⟩) (by linarith)
  · have ti : 1/2 ≤ t := by
      unfold t
      rw [le_div_iff₀ pos]
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j)
        (by exact_mod_cast Nat.le_of_not_lt e : (j:ℝ) ≤ i) 2]
    right
    rw [show L = 1-(1/2-a)^2 by unfold L a l; field_simp; ring]
    exact beyond t (1/2) a (by norm_num) (by linarith) (by norm_num) (by linarith)
      (.inr ⟨au,ti⟩) (by linarith)
#print axioms grid_miss
