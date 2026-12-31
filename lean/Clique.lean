import Parameters
import Magnitude
namespace Audit
noncomputable section
open Finset Classical
variable {k n : ℕ}
-- A target predicate in the successive-draw representation.
def target {r : ℕ} {H : Type} [DecidableEq H] (m : ℕ)
    (v : Fin r → H → ℝ) (D U V : ℝ) :=
  let P := (m:ℝ)+1+r*(2*D+1)^2
  let c := 1000*(r+1)*((m:ℝ)+1)^4*P^4
  let T := 2*(m:ℝ)*c
  let Z := 2*(r:ℝ)+1/T
  let K := ⌈D^2*(V+U)/2⌉
  let a : Fin r → Pad H m → ℤ := padded (rounded D v)
  let β := (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m)
  ∃ ys : List (Pad H m), ys.length = m ∧ β ≤ risk T c a (energy a) ys

def reductionAt (A : Input k n) (s : ℝ) (ys : List ℝ) :=
  let G := links A
  let m := Fintype.card (Token (Fin k) (Link k n) ys)
  target m (matrix s ys G cap (tau G)) (precision G (Dim (Fin k)) m) (low G) (high G)

lemma dim_eq (k : ℕ) : Dim (Fin k) = 2*k+1 := by
  simp [Dim,Ax,Fintype.card_sum]; omega

set_option maxHeartbeats 1200000 in
theorem explicit_reduction (A : Input k n) (s : ℝ) (ys : List ℝ) (arcEq : arcList n = s::ys) :
    clique A ↔ reductionAt A s ys := by
  let G := links A
  let m := Fintype.card (Token (Fin k) (Link k n) ys)
  let r := Dim (Fin k)
  have mr : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨.inl ()⟩
  have rr : 1 ≤ r := by unfold r; rw [dim_eq]; omega
  have ok := arc_ok n
  have ord := arc_sorted n
  rw [arcEq] at ok ord
  have att (z : Fin k → Lab n) (J : Finset (Link k n)) (sub : J ⊆ G) :=
    vertex_subset s ys G cap (tau G) (fun i => point (z i))
      (fun i => by rw [← arcEq]; exact point_mem _) J sub
  obtain ⟨hd,gap,hk⟩ := precision_ok G r m
  have bd := matrix_bound s ys G cap cap_sq (tau G) (tau_small G).1.le (tau_small G).2.1
  rw [matching]
  refine certified_reduction G demand (matrix s ys G cap (tau G)) basePt cap
    ((k:ℝ)+1) (η n) (tau G) (eta_bounds n).1 rfl base_norm cap_sq aligned
    (fun z e _ => misaligned z e) att (I := Fin k) s ys ord ok ?_
    rfl mr rr bd _ _ _ hd gap rfl rfl hk (r*(2*precision G r m+1)^2)
    (by positivity) (energy_bound _ bd hd)
  intro xs nd
  obtain ⟨J,sub,y,h,bits,dec⟩ := realize s ys G cap (tau G) (downward G) xs nd
  refine ⟨J,sub,y,h,bits,fun dir => ?_⟩
  obtain ⟨a,b,u,ea,eb⟩ := dec dir
  refine ⟨a,b,u,ea,fun t ht => ?_⟩
  choose z hz using fun i => point_surj (n := n) (t := t i) (by rw [arcEq]; exact ht i)
  refine ⟨z,?_⟩
  unfold basePt
  rw [show (fun i => point (z i)) = t from funext hz]
  exact eb t ht

def auditOf (A : Input k n) := reductionAt A (par n 0) (arcList n).tail

theorem clique_to_audit (A : Input k n) : clique A ↔ auditOf A := by
  apply explicit_reduction
  simp [arcList,List.range_succ_eq_map]
theorem plan_count (k : ℕ) : 2*Dim (Fin k)+1 = 4*k+3 := by rw [dim_eq]; omega
#print axioms clique_to_audit
#print axioms plan_count
