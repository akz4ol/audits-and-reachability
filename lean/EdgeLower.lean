import FixedSource
import ForcedEdges
namespace SpaceBound
open Finset Classical
variable {n b t k d : ℕ}
def ranked (G : LabelEdges n d) :=
  ∃ r : Fin n → ℕ, ∀ j x y, G j x y → r x < r y

def depth (k d : ℕ) : V b t → ℕ
  | .branch i _ => i
  | .chain _ i => k+i+1
  | .sink _ => k+d+1

lemma pull_edges (size : b = 2^k) (fit : 2*b+b*(d-1)+t ≤ n) (hn : 1 ≤ n) :
    ∃ (s : Fin n) (G : LabelEdges n d), simpleNested G ∧ ranked G ∧ ∀ U : Broken n,
      (∀ j (F : Broken n), F.card ≤ k+1 → ∀ v, labelAnswer G s v j F →
        Oracle.Reach (fun a c => G j a c ∧ (a,c) ∈ U ∧ (a,c) ∉ F) s v) →
      b*t*d ≤ U.card := by
  let S := population b t k (d-1)
  obtain ⟨f,inj⟩ := allocate S hn ((Nat.le_add_right _ 1).trans ((vertex_count size).trans fit))
  let X : Cells b t d → Bool := fun _ => true
  let G : LabelEdges n d := fun j => liftLayer k (d-1) (choices X j) f
  refine ⟨f (.branch 0 0),G,⟨?_,?_⟩,?_,?_⟩
  · rintro j a ⟨u,v,e,h,g⟩
    obtain ⟨hu,hv⟩ := endpoints size _ (optional_fit X j) e
    exact noLoop e (inj _ hu _ hv (h.trans g.symm))
  · rintro i j le a c ⟨u,v,e,h,g⟩
    refine ⟨u,v,edge_mono ?_ e,h,g⟩
    rintro w l y ⟨z,hz,eq⟩
    exact ⟨z,le.trans hz,eq⟩
  · let back := fun a => if h : ∃ u ∈ S, f u = a then h.choose else V.branch 0 0
    have rev : ∀ u ∈ S, back (f u) = u := by
      intro u hu
      have h : ∃ w ∈ S, f w = f u := ⟨u,hu,rfl⟩
      simp only [back,dif_pos h]
      exact inj _ h.choose_spec.1 _ hu h.choose_spec.2
    refine ⟨fun x => depth k d (back x),?_⟩
    rintro j _ _ ⟨u,v,e,rfl,rfl⟩
    obtain ⟨hu,hv⟩ := endpoints size _ (optional_fit X j) e
    simp only [rev u hu,rev v hv]
    cases e with
    | descend => simp [depth]
    | step w i lt => cases i <;> simp only [depth,place] <;> omega
    | finish w i z hz =>
      have hi := optional_fit X j w i z hz
      cases i <;> simp only [depth,place] <;> omega
  intro U ok
  let m := fun e : V b t × V b t => (f e.1,f e.2)
  let T := (S ×ˢ S).filter fun e => m e ∈ U
  have small : T.card ≤ U.card := by
    have h : T.image m ⊆ U := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hw).2
    have mi : Set.InjOn m (T : Set _) := by
      intro x hx y hy eq
      obtain ⟨a,c⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨r,z⟩ := mem_product.mp (mem_filter.mp hy).1
      exact Prod.ext (inj _ a _ r (congrArg Prod.fst eq)) (inj _ c _ z (congrArg Prod.snd eq))
    simpa only [card_image_of_injOn mi] using card_le_card h
  apply le_trans _ small
  apply forced_arcs size
  intro j F hf v h
  have good := (transport size _ (optional_fit X j) f inj F v).mpr h
  have budget' : (translate S f F).card ≤ k+1 :=
    card_image_le.trans ((card_filter_le _ _).trans hf)
  have path := ok j _ budget' _ good
  have back : ∀ z, Oracle.Reach (fun a c => G j a c ∧ (a,c) ∈ U ∧ (a,c) ∉ translate S f F)
      (f (.branch 0 0)) z → ∀ a ∈ S, f a = z → via k (d-1) (choices X j) T F a := by
    intro z hz
    induction hz with
    | root =>
      intro a ha eq
      have root : V.branch 0 0 ∈ S :=
        mem_union_left _ (mem_union_left _ (branch_mem (Nat.zero_le _) (by simp)))
      rw [inj _ ha _ root eq]
      exact .root
    | step _ g ih =>
      obtain ⟨⟨u,w,e,eu,ew⟩,keep,live⟩ := g
      obtain ⟨hu,hw⟩ := endpoints size _ (optional_fit X j) e
      intro a ha eq
      rw [inj _ ha _ hw (eq.trans ew.symm)]
      rw [← eu,← ew] at keep live
      refine Oracle.Reach.step (ih _ hu eu) ⟨e,mem_filter.mpr ⟨mem_product.mpr ⟨hu,hw⟩,keep⟩,?_⟩
      exact fun bad => live (mem_image.mpr ⟨(u,w),mem_filter.mpr ⟨bad,hu,hw⟩,rfl⟩)
  exact back _ path _ (mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)) rfl

theorem edge_lower (hn : 4 ≤ n) (hd : 1 ≤ d) (k : ℕ) :
    ∃ (s : Fin n) (W : Expiry n d), (∀ a, (W a a).val = 0) ∧ ranked (layers W) ∧ ∀ U : Broken n,
      (∀ j (F : Broken n), F.card ≤ k+1 → ∀ v, labelAnswer (layers W) s v j F →
        Oracle.Reach (fun a c => layers W j a c ∧ (a,c) ∈ U ∧ (a,c) ∉ F) s v) →
      n * min n (2^(k+1)*d) ≤ 16*U.card := by
  obtain ⟨l,a,t,hl,_,ha,fit,bound⟩ := extremal_parameters n k d hn hd
  obtain ⟨s,G,hG,⟨r,hr⟩,force⟩ := pull_edges (k := l) (d := a) rfl fit (by omega)
  let H : LabelEdges n d := fun j x y => ∃ h : j.val < a, G ⟨j.val,h⟩ x y
  have simple : simpleNested H := by
    constructor
    · rintro j x ⟨h,e⟩
      exact hG.1 _ _ e
    · rintro i j le x y ⟨h,e⟩
      exact ⟨lt_of_le_of_lt le h,hG.2 _ _ le x y e⟩
  obtain ⟨loop,eq⟩ := expires_spec simple
  refine ⟨s,expires H,loop,?_⟩
  rw [eq]
  refine ⟨⟨r,?_⟩,?_⟩
  · rintro j x y ⟨h,e⟩
    exact hr _ _ _ e
  intro U ok
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply force
  intro j F hf v h
  have same : H (Fin.castLE ha j) = G j := by
    funext x y
    exact propext ⟨fun ⟨_,e⟩ => e,fun e => ⟨j.isLt,e⟩⟩
  have use := ok (Fin.castLE ha j) F (by omega) v
  unfold labelAnswer at use
  rw [same] at use
  exact use h
#print axioms edge_lower
