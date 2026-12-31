import Threshold
namespace SpaceBound
def mid (x i : ℕ) := (x / 2^i / 2 * 2 + 1) * 2^i

lemma fork (x y l : ℕ) (eq : x / 2^l = y / 2^l) (ne : x ≠ y) :
    ∃ i : Fin l, mid x i = mid y i ∧ ¬(x < mid x i ↔ y < mid y i) := by
  induction l with
  | zero => simp [ne] at eq
  | succ l ih =>
    by_cases a : x / 2^l = y / 2^l
    · obtain ⟨i,h,k⟩ := ih a
      exact ⟨i.castSucc,h,k⟩
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at eq
    refine ⟨⟨l,by omega⟩,?_,?_⟩
    · simp [mid,eq]
    · change ¬(x < mid x l ↔ y < mid y l)
      unfold mid
      rw [← Nat.div_lt_iff_lt_mul (by positivity),← Nat.div_lt_iff_lt_mul (by positivity)]
      omega

abbrev Cells (b t d : ℕ) := (Fin b × Fin t) × Fin d
abbrev Family (b t d l : ℕ) := Cells b t d → Fin (2^l)
variable {b t d l p : ℕ}
def loc (x : Family b t d l) (a : Cells b t d) := a.2.val * 2^l + (x a).val

lemma inside (x : Family b t d l) (a : Cells b t d) (fit : d * 2^l ≤ p) :
    loc x a < p := by
  have h := Nat.mul_le_mul_right (2^l) a.2.isLt
  rw [Nat.succ_mul] at h
  unfold loc
  omega

def access (p : ℕ) (x : Family b t d l) (q : Cells b t d × ℕ) : Prop :=
  ∃ j : Fin d, q.1.2 ≤ j ∧ Threshold.Prefix p q.2 (loc x (q.1.1,j)+1)

lemma answer (x : Family b t d l) (a : Cells b t d) (h : ℕ) (fit : d * 2^l ≤ p) :
    access p x (a,h) ↔ loc x a < h := by
  constructor
  · rintro ⟨j,hj,hp⟩
    rw [Threshold.prefix_iff] at hp
    change a.2 ≤ j at hj
    change loc x (a.1,j)+1 ≤ p ∧ loc x (a.1,j)+1 ≤ h at hp
    rcases hj.eq_or_lt with e|e
    · subst j; exact hp.2
    have k := Nat.mul_le_mul_right (2^l) (show a.2.val + 1 ≤ j.val from e)
    rw [Nat.succ_mul] at k
    simp only [loc] at hp ⊢
    omega
  · intro ha
    exact ⟨a.2,le_rfl,(Threshold.prefix_iff _ _).mpr ⟨inside x a fit,ha⟩⟩

def ask (p : ℕ) (x : Family b t d l) (i : Cells b t d × Fin l) :=
  (i.1,min (p-1) (i.1.2.val * 2^l + mid (x i.1) i.2))

lemma distinguish (fit : d * 2^l ≤ p) (x y : Family b t d l) (ne : x ≠ y) :
    ∃ i, ask p x i = ask p y i ∧ ¬(access p x (ask p x i) ↔ access p y (ask p y i)) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
  obtain ⟨i,h,k⟩ := fork (x a) (y a) l (by
    rw [Nat.div_eq_of_lt (x a).isLt,Nat.div_eq_of_lt (y a).isLt]) (by omega)
  refine ⟨(a,i),by simp [ask,h],?_⟩
  have u := inside x a fit
  have v := inside y a fit
  simp only [ask,answer _ _ _ fit,loc] at u v ⊢
  omega
