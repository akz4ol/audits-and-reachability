import Randomized
namespace SpaceBound
open Classical
variable {k b t d l p B : ℕ} {Ω : Type} [Fintype Ω]
def node (k : ℕ) (u : Fin b) (i : ℕ) := u.val / 2^(k-i)

-- A structural edge is indexed by depth and child number. Its parent is child/2.
def sibling (k : ℕ) (u : Fin b) (i : ℕ) :=
  if node k u (i+1) % 2 = 0 then node k u (i+1)+1 else node k u (i+1)-1

inductive Tree (k : ℕ) (u : Fin b) : ℕ → ℕ → Prop
  | root : Tree k u 0 0
  | step {i y : ℕ} : Tree k u i (y/2) → i < k → y ≠ sibling k u i → Tree k u (i+1) y

lemma parent (u : Fin b) (hi : i < k) : node k u (i+1) / 2 = node k u i := by
  unfold node
  rw [Nat.div_div_eq_div_mul,← pow_succ,show k-(i+1)+1=k-i by omega]

lemma route (size : b = 2^k) (u : Fin b) (i y : ℕ) :
    Tree k u i y ↔ i ≤ k ∧ y = node k u i := by
  constructor
  · intro h
    induction h with
    | root => simp [node,Nat.div_eq_of_lt (show u.val < 2^k by rw [← size]; exact u.isLt)]
    | @step i z _ hi ne ih =>
      have a := parent u hi
      unfold sibling at ne
      split at ne <;> omega
  · rintro ⟨hi,rfl⟩
    induction i with
    | zero =>
      have eq : node k u 0 = 0 := by
        simp [node,Nat.div_eq_of_lt (show u.val < 2^k by rw [← size]; exact u.isLt)]
      rw [eq]; exact .root
    | succ i ih =>
      apply Tree.step _ hi
      · unfold sibling; split <;> omega
      · rw [parent u hi]; exact ih (by omega)

lemma isolated (size : b = 2^k) (u v : Fin b) :
    Tree k u k v.val ↔ v = u := by
  simp [route size,node,Fin.ext_iff]

-- All terminal paths decompose into a tree path, a chain prefix and one live edge.
def terminal (k p : ℕ) (x : Family b t d l) (q : Cells b t d × Fin p) : Prop :=
  ∃ v : Fin b, Tree k q.1.1.1 k v.val ∧ ∃ j : Fin d, q.1.2 ≤ j ∧
    Threshold.Prefix p (if v = q.1.1.1 then q.2.val else p) (loc x ((v,q.1.1.2),j)+1)

lemma decompose (size : b = 2^k) (x : Family b t d l) (q : Cells b t d × Fin p) :
    terminal k p x q ↔ access p x (q.1,q.2.val) := by
  simp [terminal,isolated size,access]

theorem treePositions (size : b = 2^k) (fit : d * 2^l ≤ p) (pp : 0 < p)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (m : Ω → Family b t d l → Msg B) (read : Ω → Msg B → Cells b t d × Fin p → Bool)
    (err : ∀ x a, ∑ s, w s * bit (read s (m s x) a != decide (terminal k p x a)) ≤ ε) :
    rate ε * ↑(b*t*d*l) ≤ (B : ℝ) := by
  apply positions fit pp ε hp hu w wp hw m read
  intro x a
  simpa only [decompose size] using err x a

def optionalPath (k : ℕ) (x : Cells b t d → Bool) (q : Cells b t d) : Prop :=
  ∃ v : Fin b, Tree k q.1.1 k v.val ∧ ∃ j : Fin d, q.2 ≤ j ∧
    Threshold.Prefix d (if v = q.1.1 then q.2.val else d) j.val ∧ x ((v,q.1.2),j) = true

lemma optional_iff (size : b = 2^k) (x : Cells b t d → Bool) (q : Cells b t d) :
    optionalPath k x q ↔ x q = true := by
  simp only [optionalPath,isolated size,exists_eq_left,if_true,Threshold.prefix_iff]
  constructor
  · rintro ⟨j,h,⟨_,hj⟩,a⟩
    have e : j = q.2 := by omega
    subst j
    exact a
  · intro h
    exact ⟨q.2,le_rfl,⟨q.2.isLt.le,le_rfl⟩,h⟩

theorem treeOptional (size : b = 2^k)
    (ε : ℝ) (hp : 0 ≤ ε) (hu : ε < 1/2)
    (w : Ω → ℝ) (wp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (m : Ω → (Cells b t d → Bool) → Msg B) (read : Ω → Msg B → Cells b t d → Bool)
    (err : ∀ x a, ∑ s, w s * bit (read s (m s x) a != decide (optionalPath k x a)) ≤ ε) :
    rate ε * ↑(b*t*d) ≤ (B : ℝ) := by
  have e : ∀ x a, ∑ s, w s * bit (read s (m s x) a != x a) ≤ ε := by
    intro x a
    simpa [optional_iff size] using err x a
  simpa [Cells] using optional ε hp hu w wp hw m read e
#print axioms treePositions
#print axioms treeOptional
