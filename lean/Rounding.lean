import GridSearch
namespace Audit
variable {H : Type} {r : ℕ}
noncomputable def rounded (D : ℝ) (a : Fin r → H → ℝ) (j : Fin r) (h : H) := ⌊D*a j h⌋
lemma floor_sum (D : ℝ) (a : H → ℝ) (bd : ∀ h, |a h| ≤ 2) (xs : List H) :
    |((xs.map fun h => ⌊D*a h⌋).sum : ℤ) - D*(xs.map a).sum| ≤ (xs.length:ℝ) ∧
    |(xs.map a).sum| ≤ 2*(xs.length:ℝ) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    obtain ⟨e,h⟩ := ih
    rw [abs_le] at e h
    have b := abs_le.mp (bd z)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [Int.floor_le (D*a z),Int.lt_floor_add_one (D*a z)]

lemma perturb {D m x y : ℝ} (hd : 1 ≤ D) (hm : 0 ≤ m) (e : |y-D*x| ≤ m)
    (hx : |x| ≤ 2*m) : |y^2-D^2*x^2| ≤ 5*D*m^2 := by
  have h : |y+D*x| ≤ 5*D*m := by
    rw [abs_le] at hx e ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 (by linarith : 0 ≤ D),
      mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ D)]
  rw [← mul_pow, sq_sub_sq,abs_mul]
  apply (mul_le_mul h e (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

noncomputable def realValue (a : Fin r → H → ℝ) (xs : List H) :=
  ∑ j, ((xs.map (a j)).sum)^2
theorem rounding {D m U Y : ℝ} (hd : 1 ≤ D) (hm : 0 ≤ m)
    (gap : 100*r*m^2 < D*(Y-U)) (a : Fin r → H → ℝ) (bd : ∀ j h, |a j h| ≤ 2)
    (xs : List H) (len : (xs.length:ℝ) ≤ m) :
    let N : ℤ := ∑ j, ((xs.map (rounded D a j)).sum)^2
    let K : ℤ := ⌈D^2*(Y+U)/2⌉
    (Y ≤ realValue a xs → K ≤ N) ∧ (realValue a xs ≤ U → N < K) := by
  have dp : 0 < D := by linarith
  have e (j : Fin r) :
      |(((xs.map (rounded D a j)).sum:ℤ):ℝ)^2-D^2*(xs.map (a j)).sum^2| ≤ 5*D*m^2 := by
    obtain ⟨e,h⟩ := floor_sum D (a j) (bd j) xs
    exact perturb hd hm (e.trans len) (by linarith)
  have all := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => e j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,abs_le] at all
  have g := mul_lt_mul_of_pos_left gap dp
  have z : 0 ≤ (r:ℝ)*D*m^2 := by positivity
  dsimp only [realValue]
  constructor
  · intro yes
    rw [Int.ceil_le,Int.cast_sum]
    simp only [Int.cast_pow]
    linarith [mul_le_mul_of_nonneg_left yes (sq_nonneg D)]
  · intro no
    rw [← not_le,Int.ceil_le,Int.cast_sum]
    simp only [Int.cast_pow]
    linarith [mul_le_mul_of_nonneg_left no (sq_nonneg D)]
#print axioms rounding
