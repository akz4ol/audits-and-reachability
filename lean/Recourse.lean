import Threshold

namespace Threshold
/-- Spine coordinates are reversed: b is the source, 0 is the last spine
vertex. Shortcut i goes from i+1 to hub i. At stage i+1 the test cuts
the step i+1 -> i. -/
inductive Vertex (b : ℕ)
  | spine : Fin (b+1) → Vertex b
  | hub : Fin b → Vertex b
  | sink : Fin b → Vertex b
  deriving DecidableEq

open Vertex
variable {b : ℕ}

inductive Edge (stage : ℕ) : Vertex b → Vertex b → Prop
| chain (x : Fin b) : Edge stage (spine x.succ) (spine x.castSucc)
| base (u : Fin b) : Edge stage (spine 0) (hub u)
| jump (u : Fin b) (ok : u.val < stage) : Edge stage (spine u.succ) (hub u)
| finalEdge (u v : Fin b) : Edge stage (hub u) (sink v)

def cut (i : Fin b) (x y : Vertex b) : Prop :=
  (x,y) ≠ (spine i.succ, spine i.castSucc)

inductive Path (R : Vertex b → Vertex b → Prop) : Vertex b → Prop
| root : Path R (spine (Fin.last b))
| next {x y : Vertex b} : Path R x → R x y → Path R y

def live (i : Fin b) (R : Vertex b → Vertex b → Prop) (x y : Vertex b) :=
  R x y ∧ cut i x y

lemma spinePath (i : Fin b) (x : Fin (b+1)) (hx : i.val < x.val) :
    Path (live i (Edge (i.val+1))) (spine x) := by
  induction x using Fin.reverseInduction with
  | last => exact .root
  | cast j ih =>
    change i.val < j.val at hx
    apply Path.next (ih (by simp; omega))
    refine ⟨.chain j, ?_⟩
    simp [cut]
    omega

lemma sinkPath (i v : Fin b) :
    Path (live i (Edge (i.val+1))) (sink v) := by
  have H := spinePath i i.succ (by simp)
  have J : Path (live i (Edge (i.val+1))) (hub i) :=
    .next H ⟨.jump i (by omega), by simp [cut]⟩
  exact .next J ⟨.finalEdge i v, by simp [cut]⟩

def valid (i : Fin b) : Vertex b → Prop
| spine z => i.val < z.val
| hub u => u = i
| sink _ => True

lemma isolated (i : Fin b) (R : Vertex b → Vertex b → Prop)
    (sub : ∀ x y, R x y → Edge (i.val+1) x y)
    {v} (P : Path (live i R) v) : valid i v := by
  induction P with
  | root => simp [valid]
  | @next x y _ h ih =>
    obtain ⟨e,ne⟩ := h
    have he := sub x y e
    cases he with
    | chain j =>
      simp [valid] at ih ⊢
      simp [cut] at ne
      omega
    | base u => simp [valid] at ih
    | jump u ok =>
      simp [valid] at ih ⊢
      omega
    | finalEdge => trivial

theorem mustKeep (i v : Fin b) (R : Vertex b → Vertex b → Prop)
    (sub : ∀ x y, R x y → Edge (i.val+1) x y)
    (preserves : ∀ y, Path (live i (Edge (i.val+1))) y → Path (live i R) y) :
    R (hub i) (sink v) := by
  have h := preserves _ (sinkPath i v)
  cases h with
  | @next x _ pre h =>
    have e := sub _ _ h.1
    cases e with
    | finalEdge u _ =>
      have eu : u = i := isolated i R sub pre
      subst u
      exact h.1

noncomputable def selected (R : Vertex b → Vertex b → Prop) :
    Finset (Fin b × Fin b) := by
  classical
  exact Finset.univ.filter fun p => R (hub p.1) (sink p.2)

/-- Counts only the hub-to-terminal additions, a lower bound on total cost.
Correctness is required only on the designated cut at each step. -/
theorem sequence_bound (R : ℕ → Vertex b → Vertex b → Prop)
    (sub : ∀ (i : Fin b) x y, R (i.val+1) x y → Edge (i.val+1) x y)
    (preserves : ∀ (i : Fin b) y, Path (live i (Edge (i.val+1))) y →
       Path (live i (R (i.val+1))) y)
    (S : ℕ) (cap : (selected (R 0)).card ≤ S) :
    b*b ≤ S + ∑ i ∈ Finset.range b,
      (selected (R (i+1)) \ selected (R i)).card := by
  apply recourse (fun i => selected (R i)) cap
  intro i j
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mustKeep i j _ (sub i) (preserves i)
end Threshold
#print axioms Threshold.sequence_bound
