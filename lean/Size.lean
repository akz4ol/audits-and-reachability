import Hardness
import Mathlib.Tactic.GCongr
namespace Audit
open Finset
variable {k n : ℕ}
def linksBound (k n : ℕ) := (k*k)*(((n+1)*2)*((n+1)*2))
def itemBound (k n : ℕ) := 1+(k*((n+1)*2)+linksBound k n)
def populationBound (s : ℕ) :=
  let M := itemBound s s
  let D := Dnat s (linksBound s s) (2*s+1) M
  let C := Cnat M (2*s+1) D
  (M+M)*(2*M*C+C)

theorem slots_size (k n : ℕ) : Fintype.card (Link k n) ≤ linksBound k n := by
  have a : Fintype.card (Pair k) ≤ k*k := by
    simpa using Fintype.card_le_of_injective (fun p : Pair k => p.val) Subtype.val_injective
  simp only [Link,Lab,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,linksBound]
  exact Nat.mul_le_mul_right _ a

theorem item_size (k n : ℕ) : count k n ≤ itemBound k n := by
  have t : (arcList n).tail.length = n := by simp [arcList]
  simp only [count,Items,Token,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,t,itemBound]
  have h := slots_size k n
  simp only [Link,Lab,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  omega

lemma family_size (k n : ℕ) : Fintype.card (Families k n) = count k n + count k n := by
  simp [Families,Pad,Fintype.card_sum,count]

theorem population_size (A : Input k n) :
    Fintype.card (Families k n)*((output A).T+(output A).c) ≤ populationBound (k+n+1) := by
  let s := k+n+1
  have hk : k ≤ s := by unfold s; omega
  have hn : n ≤ s := by unfold s; omega
  have r : Dim (Fin k) ≤ 2*s+1 := by rw [dim_eq]; omega
  have b : linksBound k n ≤ linksBound s s := by unfold linksBound; gcongr
  have e : (links A).card ≤ linksBound s s := (card_le_univ _).trans ((slots_size k n).trans b)
  have m : count k n ≤ itemBound s s := (item_size k n).trans (by unfold itemBound; gcongr)
  have d : Dnat n (links A).card (Dim (Fin k)) (count k n) ≤
      Dnat s (linksBound s s) (2*s+1) (itemBound s s) := by unfold Dnat; gcongr
  have c : Cnat (count k n) (Dim (Fin k)) (Dnat n (links A).card (Dim (Fin k)) (count k n)) ≤
      Cnat (itemBound s s) (2*s+1) (Dnat s (linksBound s s) (2*s+1) (itemBound s s)) := by
    unfold Cnat Pnat; gcongr
  rw [family_size]
  simp only [output,construct,populationBound]
  exact Nat.mul_le_mul (Nat.add_le_add m m)
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 m) c) c)

-- A degree certificate, independent of both input dimensions.
inductive Poly : (ℕ → ℕ) → Prop
| const (c : ℕ) : Poly (fun _ => c)
| arg : Poly (fun i => i)
| add {a b} : Poly a → Poly b → Poly (fun i => a i+b i)
| mul {a b} : Poly a → Poly b → Poly (fun i => a i*b i)
| pow {a} (p : ℕ) : Poly a → Poly (fun i => a i^p)
lemma polynomial_size : Poly populationBound := by
  have x := Poly.arg
  have u := Poly.const 1
  have b := Poly.const 2
  have l := Poly.mul (.add x u) b
  have e : Poly (fun s => linksBound s s) := .mul (.mul x x) (.mul l l)
  have m : Poly (fun s => itemBound s s) := .add u (.add (.mul x l) e)
  have r := Poly.add (.mul b x) u
  have d : Poly (fun s => Dnat s (linksBound s s) (2*s+1) (itemBound s s)) :=
    .mul (.mul (.mul (.mul (.const 640000) (.add r u)) (.pow 2 (.add m u)))
      (.pow 2 (.add e u))) (.pow 4 (.add x u))
  have p := Poly.add (.add m u) (.mul r (.pow 2 (.add (.mul b d) u)))
  have c : Poly (fun s => Cnat (itemBound s s) (2*s+1) (Dnat s (linksBound s s) (2*s+1) (itemBound s s))) :=
    .mul (.mul (.mul (.const 1000) (.add r u)) (.pow 4 (.add m u))) (.pow 4 p)
  exact .mul (.add m m) (.add (.mul (.mul b m) c) c)
#print axioms population_size
#print axioms polynomial_size
