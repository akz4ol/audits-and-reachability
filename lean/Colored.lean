import Labels
import Realize
namespace Audit
open Finset
noncomputable section
abbrev Pair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
abbrev Link (k n : ℕ) := Pair k × Lab n × Lab n
abbrev Input (k n : ℕ) := Pair k → Fin (n+1) → Fin (n+1) → Bool
variable {k n : ℕ}
def clique (A : Input k n) := ∃ z : Fin k → Fin (n+1), ∀ p : Pair k, A p (z p.val.1) (z p.val.2) = true
def links (A : Input k n) : Finset (Link k n) :=
  univ.filter fun e => A e.1 e.2.1.1 e.2.2.1 ∧ e.2.1.2 = true ∧ e.2.2.2 = true
def demand (z : Fin k → Lab n) (p : Pair k) := (z p.val.1,z p.val.2)
lemma matching (A : Input k n) : clique A ↔ consistent (links A) demand := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨fun i => (z i,true),fun p => by simp [links,demand,h]⟩
  · rintro ⟨z,h⟩
    exact ⟨fun i => (z i).1,fun p => ((mem_filter.mp (h p)).2).1⟩

def sparse (p : Pair k) (a b : ℝ) (i : Fin k) :=
  (if i = p.val.1 then a else 0)+(if i = p.val.2 then b else 0)
def cap (e : Link k n) :=
  vec (η n-2) (sparse e.1 (X e.2.1) (X e.2.2)) (sparse e.1 (Y e.2.1) (Y e.2.2))
def basePt (z : Fin k → Lab n) := labelVec (fun i => point (z i))

lemma cap_dot (v : Fin (Dim (Fin k)) → ℝ) (e : Link k n) :
    dot v (cap e) = anc v*(η n-2) +
      (fstV v e.1.val.1*X e.2.1+sndV v e.1.val.1*Y e.2.1) +
      (fstV v e.1.val.2*X e.2.2+sndV v e.1.val.2*Y e.2.2) := by
  rw [cap,dot_vec]
  simp [sparse,mul_add,mul_ite,sum_add_distrib]
  ring
lemma cap_sq (e : Link k n) : sq (cap e) ≤ 6 := by
  have h := cap_dot (cap e) e
  have ne : e.1.val.1 ≠ e.1.val.2 := e.1.property.ne
  have q : dot (cap e) (cap e) = sq (cap e) := by simp [dot,sq,pow_two]
  rw [q] at h
  rw [h]
  simp only [cap,vec_a,vec_x,vec_y,sparse,ite_true,if_neg ne,if_neg ne.symm]
  nlinarith [unit e.2.1,unit e.2.2,(eta_bounds n).1,(eta_bounds n).2]
lemma base_norm (z : Fin k → Lab n) : sq (basePt z) = (k:ℝ)+1 := by
  unfold basePt labelVec
  rw [sq_vec]
  have eq (i : Fin k) : signedProj 1 0 (point (z i))^2 + signedProj 0 1 (point (z i))^2 = 1 := unit _
  simp [eq,add_comm]
lemma aligned (z : Fin k → Lab n) (p : Pair k) :
    dot (basePt z) (cap (p,demand z p)) = η n := by
  rw [cap_dot]
  simp only [basePt,labelVec,vec_a,vec_x,vec_y,demand]
  unfold X Y
  have h := unit (z p.val.1)
  have g := unit (z p.val.2)
  unfold X Y at h g
  linarith
lemma misaligned (z : Fin k → Lab n) (e : Link k n) (h : e.2 ≠ demand z e.1) :
    dot (basePt z) (cap e) ≤ 0 := by
  rw [cap_dot]
  simp only [basePt,labelVec,vec_a,vec_x,vec_y]
  change 1*(η n-2) + (X (z e.1.val.1)*X e.2.1+Y (z e.1.val.1)*Y e.2.1) +
      (X (z e.1.val.2)*X e.2.2+Y (z e.1.val.2)*Y e.2.2) ≤ 0
  by_cases a : z e.1.val.1 = e.2.1
  · have b : z e.1.val.2 ≠ e.2.2 := fun b => h (Prod.ext a.symm b.symm)
    linarith [label_le (z e.1.val.1) e.2.1,label_strict _ _ b]
  · linarith [label_strict _ _ a,label_le (z e.1.val.2) e.2.2]
#print axioms matching
#print axioms misaligned
