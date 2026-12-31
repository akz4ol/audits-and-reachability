import Matching
import Planar
namespace Audit
open Finset
variable {P L Z H : Type} [Fintype P] [DecidableEq P] [DecidableEq L] {r : ℕ}
variable [Fintype H] [DecidableEq H] {m : ℕ}

lemma improve (x y : Fin r → ℝ) (h : dot x x ≤ dot x y) : sq x ≤ sq y := by
  have k := sum_le_sum (s := univ) (fun i _ =>
    (show 2*(x i*y i) ≤ (x i)^2+(y i)^2 by nlinarith [sq_nonneg (x i-y i)]))
  rw [← mul_sum,sum_add_distrib] at k
  unfold dot at h
  unfold sq
  simp only [pow_two] at k ⊢
  linarith

lemma anchor (x : ℝ) (hx : x ≤ 1/2) : (-x)^2 ≤ (1-x)^2 := by nlinarith

theorem certified_reduction (G : Finset (P × L)) (want : Z → P → L)
    (v : Fin r → H → ℝ) (base : Z → Fin r → ℝ) (w : P × L → Fin r → ℝ)
    (R η τ : ℝ) (hp : 0 < η) (ht : τ = η/(100*((G.card:ℝ)+1)^2))
    (norm : ∀ z, sq (base z) = R) (hw : ∀ e, sq (w e) ≤ 6)
    (matchEq : ∀ z i, dot (base z) (w (i,want z i)) = η)
    (miss : ∀ z e, e ∈ G → e.2 ≠ want z e.1 → dot (base z) (w e) ≤ 0)
    (attain : ∀ z J, J ⊆ G → ∃ xs : List H, xs.Nodup ∧
      sq (fun i => base z i + τ*total J w i) ≤ realValue v xs)
    {I : Type} [Fintype I] (s : ℝ) (ys : List ℝ)
    (order : (s::ys).Pairwise (· ≤ ·)) (ok : ∀ y ∈ s::ys, arc y)
    (decomposition : ∀ xs : List H, xs.Nodup → ∃ J, J ⊆ G ∧ ∃ repaired : Fin r → ℝ,
      realValue v xs ≤ sq repaired ∧ ∃ bits : I → ℕ → Bool × Bool,
      ∀ dir : Fin r → ℝ, ∃ (a b : I → ℝ) (shift : ℝ),
      dot dir repaired = shift + ∑ i, selectedProj (a i) (b i) s s (bits i) ys ∧
      ∀ t : I → ℝ × Bool, (∀ i, (t i).1 ∈ s::ys) →
        ∃ z, dot dir (fun i => base z i + τ*total J w i) =
          shift + ∑ i, signedProj (a i) (b i) (t i))
    (card : Fintype.card H = m) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (bd : ∀ j h, |v j h| ≤ 2)
    (D U Y : ℝ) (hd : 1 ≤ D) (gap : 100*r*(m:ℝ)^2 < D*(Y-U))
    (upper : U = R+2*τ*η*((Fintype.card P:ℝ)-1)+τ*η/10)
    (lower : Y = R+2*τ*η*Fintype.card P)
    (hk : 1 ≤ ⌈D^2*(Y+U)/2⌉)
    (boundMax : ℝ) (hl : 0 ≤ boundMax) (bound : ∀ h : Pad H m, energy (padded (rounded D v)) h ≤ boundMax) :
    let P := (m:ℝ)+1+boundMax
    let c := 1000*(r+1)*((m:ℝ)+1)^4*P^4
    let T := 2*(m:ℝ)*c
    let Z := 2*(r:ℝ)+1/T
    let K := ⌈D^2*(Y+U)/2⌉
    let a : Fin r → Pad H m → ℤ := padded (rounded D v)
    let β := (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m)
    consistent G want ↔ ∃ ys : List (Pad H m), ys.length = m ∧ β ≤ risk T c a (energy a) ys := by
  subst U
  subst Y
  have sep := geometry G want v base w R η τ hp ht norm hw matchEq miss attain (by
    intro xs nodup
    obtain ⟨J,sub,y,hy,bits,h⟩ := decomposition xs nodup
    obtain ⟨a,b,u,eq,asm⟩ := h y
    obtain ⟨z,hz⟩ := plane_sum s ys order ok a b bits u
      (fun z => dot y (fun i => base z i + τ*total J w i)) asm
    rw [← eq] at hz
    exact ⟨z,J,sub,hy.trans (improve _ _ hz)⟩)
  exact transfer card hm hr _ v bd D _ _ hd gap sep.1 sep.2 hk boundMax hl bound
#print axioms certified_reduction
