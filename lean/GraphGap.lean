import Compile
import Margins
namespace Audit
open Finset Classical
noncomputable section
def robust {H : Type} [Fintype H] [DecidableEq H] {r m : ℕ} (x : Instance r m H) :=
  ∀ (ys : List H), ys.length = m →
    let value := ((∑ j, (binom x.T x.c (x.a j) ys + binom x.T x.c (fun h => -x.a j h) ys)) +
      1/(x.T:ℝ)*binom x.T x.c (diagonalInt x.a) ys)/(2*r+1/(x.T:ℝ))
    1/(8*(x.T:ℝ)^2*(2*r+1)) < |value - cutpoint r m x.T x.c x.K|

theorem construct_gap {H : Type} [Fintype H] [DecidableEq H] {r m : ℕ}
    (v : Fin r → H → ℝ) (D : ℕ) (U V : ℝ)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hd : 1 ≤ D)
    (bd : ∀ j i, |v j i| ≤ 2)
    (hk : 1 ≤ ⌈(D:ℝ)^2*(V+U)/2⌉) :
    robust (construct m v D U V) := by
  have c : (Cnat m r D:ℝ) = 1000*(r+1)*((m:ℝ)+1)^4*(Pnat m r D:ℝ)^4 := by
    unfold Cnat; push_cast; rfl
  obtain ⟨_,t,p⟩ := enough (by exact_mod_cast hr : (1:ℝ) ≤ r) (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (by exact_mod_cast (show 1 ≤ Pnat m r D by unfold Pnat; omega)) c rfl
  obtain ⟨a,b⟩ := boxes (m := m) (padded (m := m) (rounded D v)) _
    (energy_bound v bd (by exact_mod_cast hd : (1:ℝ) ≤ D))
  have e : (m:ℝ)+1+r*(2*(D:ℝ)+1)^2 ≤ Cnat m r D := by simpa [Pnat] using p
  let x := construct m v D U V
  have ct : x.c ≤ x.T := by simp only [x,construct]; exact_mod_cast t
  have ha : ∀ j h, |(x.a j h:ℝ)|+m ≤ x.c := fun j i => (a j i).trans e
  have hb : ∀ h, |energy x.a h|+m ≤ x.c := fun i => (b i).trans e
  intro ys len
  have gap := probability_gap (P := (m:ℝ)+1+r*(2*(D:ℝ)+1)^2) (c := x.c) (T := x.T)
    hm hr (by linarith [Nat.cast_nonneg (α := ℝ) m, show (0:ℝ) ≤ r*(2*(D:ℝ)+1)^2 by positivity])
    (by simpa [x,construct,Pnat] using c) (by simp [x,construct])
    x.a (energy x.a) (fun _ => rfl) a b x.K hk ys len
  have d := valid_counts x.T x.c m (diagonalInt x.a) ct (by simpa [cast_diag] using hb)
  have u (j) := valid_counts x.T x.c m (x.a j) ct (ha j)
  have v' (j) := valid_counts x.T x.c m (fun h => -x.a j h) ct (by simpa using ha j)
  have ed := d.2 ys len
  have f (j) := (v' j).2 ys len
  simp only [cast_diag] at ed
  simp only [Int.cast_neg] at f
  simp only [risk,ed,f,fun j => (u j).2 ys len] at gap
  exact gap

variable {k n : ℕ}
set_option maxHeartbeats 2000000 in
theorem graph_gap (g : Graph n) (k : ℕ) :
    let x := Code.emit (copies g k)
    x.legal ∧ (hasClique g k ↔ x.accepts) ∧ robust x := by
  dsimp only
  rw [Code.emit_eq]
  refine ⟨(graph_reduction g k).1,(graph_reduction g k).2.1,?_⟩
  let A := copies g k
  let G := links A
  let m := count k n
  let r := Dim (Fin k)
  let D := Dnat n G.card r m
  have eq : (D:ℝ) = precision G r m := integral G r m
  obtain ⟨hd,_,hk⟩ := precision_ok G r m
  rw [← eq] at hd hk
  have mr : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨.inl ()⟩
  have rr : 1 ≤ r := by unfold r; rw [dim_eq]; omega
  have bd := matrix_bound (par n 0) (arcList n).tail G cap cap_sq (tau G) (tau_small G).1.le (tau_small G).2.1
  exact construct_gap _ D (low G) (high G) rr mr (by exact_mod_cast hd) bd hk
#print axioms graph_gap

def auditValue {H : Type} [Fintype H] [DecidableEq H] {r m : ℕ} (x : Instance r m H) (ys : List H) :=
  ((∑ j, (binom x.T x.c (x.a j) ys + binom x.T x.c (fun h => -x.a j h) ys)) +
    1/(x.T:ℝ)*binom x.T x.c (diagonalInt x.a) ys)/(2*r+1/(x.T:ℝ))

theorem estimate_decides {H : Type} [Fintype H] [DecidableEq H] {r m : ℕ}
    (x : Instance r m H) (gap : robust x) (z : ℝ)
    (near : ∃ ys : List H, ys.length = m ∧ z ≤ auditValue x ys + 1/(8*(x.T:ℝ)^2*(2*r+1)))
    (upper : ∀ ys : List H, ys.length = m → auditValue x ys ≤ z + 1/(8*(x.T:ℝ)^2*(2*r+1))) :
    x.accepts ↔ cutpoint r m x.T x.c x.K ≤ z := by
  let β := cutpoint r m x.T x.c x.K
  let δ := 1/(8*(x.T:ℝ)^2*(2*r+1))
  constructor
  · rintro ⟨ys,h,win⟩
    change β ≤ auditValue x ys at win
    have g : δ < |auditValue x ys - β| := gap ys h
    rw [abs_of_nonneg (sub_nonneg.mpr win)] at g
    have u : auditValue x ys ≤ z + δ := upper ys h
    change β ≤ z
    linarith
  · intro hz
    obtain ⟨ys,h,y⟩ := near
    refine ⟨ys,h,?_⟩
    change β ≤ auditValue x ys
    by_contra! bad
    have g : δ < |auditValue x ys - β| := gap ys h
    rw [abs_of_neg (sub_neg.mpr bad)] at g
    change z ≤ auditValue x ys + δ at y
    change β ≤ z at hz
    linarith
#print axioms estimate_decides
