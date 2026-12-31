import Size
namespace Audit
open Finset Classical
noncomputable section
variable {k n : ℕ}
-- A coordinate can depend on one edge test and the common count E.
def selectBit (A : Input k n) : Families k n → Bool
  | .inl (.inr (.inr e)) => decide (e ∈ links A)
  | _ => true

def lookup (k n e : ℕ) (j : Fin (Dim (Fin k))) (h : Families k n) : ℤ :=
  let D := Dnat n e (Dim (Fin k)) (count k n)
  let t := η n/(100*((e:ℝ)+1)^2)
  padded (rounded D (matrix (par n 0) (arcList n).tail univ cap t)) j h

set_option maxHeartbeats 800000 in
theorem local_table (A : Input k n) (j : Fin (Dim (Fin k))) (h : Families k n) :
    (output A).a j h = if selectBit A h then lookup k n (links A).card j h else 0 := by
  rcases h with (a|p|e)|d
  · rfl
  · rcases p with ⟨i,u,b⟩; rfl
  · by_cases he : e ∈ links A
    · simp [output,construct,padded,selectBit,he,lookup,rounded,matrix,tau]
    · simp [output,construct,padded,selectBit,he,rounded,matrix]
  · rfl

lemma common_parameters (A B : Input k n) (h : (links A).card = (links B).card) :
    (output A).T = (output B).T ∧ (output A).c = (output B).c ∧ (output A).K = (output B).K := by
  simp [output,construct,low,high,tau,h]

def entries (s : ℕ) := (linksBound s s+1)*(2*s+1)*(itemBound s s+itemBound s s)
lemma entries_poly : Poly entries := by
  have x := Poly.arg
  have u := Poly.const 1
  have b := Poly.const 2
  have l := Poly.mul (.add x u) b
  have e : Poly (fun s => linksBound s s) := .mul (.mul x x) (.mul l l)
  have m : Poly (fun s => itemBound s s) := .add u (.add (.mul x l) e)
  exact .mul (.mul (.add e u) (.add (.mul b x) u)) (.add m m)

lemma table_size (k n : ℕ) :
    (Fintype.card (Link k n)+1)*Dim (Fin k)*Fintype.card (Families k n) ≤ entries (k+n+1) := by
  let s := k+n+1
  have hk : k ≤ s := by unfold s; omega
  have hn : n ≤ s := by unfold s; omega
  have b : linksBound k n ≤ linksBound s s := by unfold linksBound; gcongr
  have m : count k n ≤ itemBound s s := (item_size k n).trans (by unfold itemBound; gcongr)
  rw [family_size,dim_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right ((slots_size k n).trans b) 1)
    (by unfold s at *; omega)) (Nat.add_le_add m m)

theorem bounded_reduction (g : Graph n) (k : ℕ) :
    let A := copies g k
    let x := output A
    x.legal ∧ (hasClique g k ↔ x.accepts) ∧
    2*Dim (Fin k)+1 = 4*k+3 ∧
    Fintype.card (Families k n)*(x.T+x.c) ≤ populationBound (k+n+1) ∧
    Poly populationBound ∧ Poly entries ∧
    (Fintype.card (Link k n)+1)*Dim (Fin k)*Fintype.card (Families k n) ≤ entries (k+n+1) ∧
    ∀ j h, x.a j h = if selectBit A h then lookup k n (links A).card j h else 0 := by
  obtain ⟨a,b,c⟩ := graph_reduction g k
  exact ⟨a,b,c,population_size _,polynomial_size,entries_poly,table_size _ _,local_table _⟩
#print axioms bounded_reduction
#print axioms common_parameters
