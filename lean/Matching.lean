import Caps
import Transfer
namespace Audit
open Finset
variable {P L Z H : Type} [Fintype P] [DecidableEq P] [DecidableEq L] {r : ℕ}
def consistent (G : Finset (P × L)) (want : Z → P → L) :=
  ∃ z : Z, ∀ i : P, (i,want z i) ∈ G

lemma missing (G : Finset (P × L)) (want : Z → P → L) (no : ¬consistent G want)
    (z : Z) (J : Finset (P × L)) (sub : J ⊆ G) :
    ((J.filter (fun e => decide (e.2 = want z e.1))).card:ℝ) ≤ (Fintype.card P:ℝ)-1 := by
  let S := J.filter (fun e => decide (e.2 = want z e.1))
  have hit (e) (h : e ∈ S) : e.2 = want z e.1 := of_decide_eq_true (mem_filter.mp h).2
  have inj : Set.InjOn Prod.fst (↑S : Set (P × L)) := by
    intro x hx y hy eq
    exact Prod.ext eq ((hit x hx).trans ((congrArg (want z) eq).trans (hit y hy).symm))
  have ne : S.image Prod.fst ≠ univ := by
    intro eq
    apply no
    refine ⟨z,fun i => ?_⟩
    obtain ⟨⟨a,b⟩,ha,hi⟩ := mem_image.mp (eq.symm ▸ mem_univ i : i ∈ S.image Prod.fst)
    change a = i at hi
    subst i
    rw [← show b = want z a from hit (a,b) ha]
    exact sub (mem_filter.mp ha).1
  have lt := card_lt_card (show S.image Prod.fst ⊂ univ from
    ⟨subset_univ _,fun h => ne (Subset.antisymm (subset_univ _) h)⟩)
  rw [card_image_of_injOn inj,card_univ] at lt
  rw [le_sub_iff_add_le]
  exact_mod_cast (show S.card+1 ≤ Fintype.card P from lt)

-- P indexes colour pairs. L is the ordered pair of signed labels.
-- The two base hypotheses express vertex attainment and convex domination.
theorem geometry (G : Finset (P × L)) (want : Z → P → L)
    (v : Fin r → H → ℝ) (base : Z → Fin r → ℝ) (w : P × L → Fin r → ℝ)
    (R η τ : ℝ) (hp : 0 < η) (ht : τ = η/(100*((G.card:ℝ)+1)^2))
    (norm : ∀ z, sq (base z) = R) (hw : ∀ e, sq (w e) ≤ 6)
    (matchEq : ∀ z i, dot (base z) (w (i,want z i)) = η)
    (miss : ∀ z e, e ∈ G → e.2 ≠ want z e.1 → dot (base z) (w e) ≤ 0)
    (attain : ∀ z J, J ⊆ G → ∃ xs : List H, xs.Nodup ∧
      sq (fun i => base z i + τ*total J w i) ≤ realValue v xs)
    (dom : ∀ xs : List H, xs.Nodup → ∃ z J, J ⊆ G ∧
      realValue v xs ≤ sq (fun i => base z i + τ*total J w i)) :
    (consistent G want → ∃ xs : List H, xs.Nodup ∧
      R+2*τ*η*Fintype.card P ≤ realValue v xs) ∧
    (¬consistent G want → ∀ xs : List H, xs.Nodup →
      realValue v xs ≤ R+2*τ*η*((Fintype.card P:ℝ)-1)+τ*η/10) := by
  constructor
  · rintro ⟨z,hz⟩
    let f (i : P) := (i,want z i)
    let J := univ.image f
    have card : J.card = Fintype.card P := by
      rw [show J = univ.image f from rfl,card_image_of_injective _ (show Function.Injective f from
        fun _ _ eq => congrArg Prod.fst eq),card_univ]
    have sub : J ⊆ G := by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact hz i
    obtain ⟨xs,hx,a⟩ := attain z J sub
    have h := cap_yes J (base z) w η τ (by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact matchEq z i)
    rw [norm,card] at h
    exact ⟨xs,hx,h.trans a⟩
  · intro no xs hx
    obtain ⟨z,J,sub,a⟩ := dom xs hx
    apply a.trans
    rw [← norm z]
    apply cap_no J (base z) w hw hp (by exact_mod_cast card_le_card sub : (J.card:ℝ) ≤ G.card)
      ht (fun e => decide (e.2 = want z e.1)) (missing G want no z J sub)
    rintro ⟨i,l⟩ he
    by_cases h : l = want z i
    · subst l; simp [matchEq]
    · simpa [h] using miss z (i,l) (sub he) h
#print axioms geometry
