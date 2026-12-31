import Union
import Mathlib.Data.Finset.Max
namespace CutBound
open Finset Oracle
variable {V : Type} [DecidableEq V]
def out (G : Finset (V × V)) (U : Finset V) := G.filter fun e => e.1 ∈ U ∧ e.2 ∉ U
def fromV (G : Finset (V × V)) (x : V) := G.filter fun e => e.1 = x

lemma submod (G : Finset (V × V)) (U W : Finset V) :
    (out G (U ∩ W)).card + (out G (U ∪ W)).card ≤ (out G U).card + (out G W).card := by
  rw [← card_union_add_card_inter,← card_union_add_card_inter (out G U) (out G W)]
  apply Nat.add_le_add <;> apply card_le_card <;> intro e h <;>
    simp only [out,mem_union,mem_inter,mem_filter] at * <;> tauto

def expand (G : Finset (V × V)) (t : V) (U : Finset V) :=
  U ∪ ((out G U).image Prod.snd).erase t

lemma expand_cap (G : Finset (V × V)) (t : V) (U : Finset V)
    (deg : ∀ x, (fromV G x).card ≤ 2) :
    (out G (expand G t U)).card ≤ (out G U).card * 2 := by
  let D (e : V × V) := if e.2 = t then {e} else fromV G e.2
  have sub : out G (expand G t U) ⊆ (out G U).biUnion D := by
    intro e he
    obtain ⟨eg,src,dst⟩ := mem_filter.mp he
    rcases mem_union.mp src with src|src
    · have old : e ∈ out G U := mem_filter.mpr ⟨eg,src,fun h => dst (mem_union_left _ h)⟩
      have eq : e.2 = t := by
        by_contra ne
        exact dst (mem_union_right _ (mem_erase.mpr ⟨ne,mem_image_of_mem _ old⟩))
      exact mem_biUnion.mpr ⟨e,old,by simp [D,eq]⟩
    · obtain ⟨ne,h⟩ := mem_erase.mp src
      obtain ⟨a,ha,eq⟩ := mem_image.mp h
      have at' : a.2 ≠ t := fun g => ne (eq.symm.trans g)
      refine mem_biUnion.mpr ⟨a,ha,?_⟩
      rw [show D a = fromV G a.2 by simp [D,at']]
      exact mem_filter.mpr ⟨eg,eq.symm⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  have cap (e) : (D e).card ≤ 2 := by
    unfold D; split
    · simp
    · exact deg _
  exact (sum_le_sum (fun e _ => cap e)).trans (by simp)

variable [Fintype V]
theorem farthest (G : Finset (V × V)) (t : V) (L : Finset V) (ht : t ∉ L) :
    ∃ U : Finset V, L ⊆ U ∧ t ∉ U ∧ (out G U).card ≤ (out G L).card ∧
      ∀ W : Finset V, U ⊂ W → t ∉ W → (out G U).card < (out G W).card := by
  let S := univ.filter fun U : Finset V => L ⊆ U ∧ t ∉ U
  obtain ⟨A,ha,lo⟩ := exists_min_image S (fun U => (out G U).card)
    ⟨L,mem_filter.mpr ⟨mem_univ _,Subset.rfl,ht⟩⟩
  let M := S.filter fun U => (out G U).card = (out G A).card
  obtain ⟨U,hu,hi⟩ := exists_max_image M card ⟨A,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨us,eq⟩ := mem_filter.mp hu
  obtain ⟨sub,ne⟩ := (mem_filter.mp us).2
  refine ⟨U,sub,ne,eq.trans_le (lo L (mem_filter.mpr ⟨mem_univ _,Subset.rfl,ht⟩)),?_⟩
  intro W hw htw
  have ws : W ∈ S := mem_filter.mpr ⟨mem_univ _,sub.trans hw.1,htw⟩
  rw [eq]
  exact lt_of_le_of_ne (lo W ws) (fun e => (card_lt_card hw).not_ge (hi W (mem_filter.mpr ⟨ws,e.symm⟩)))

def inside (G : Finset (V × V)) (s : V) (R : Finset V) :=
  Reach (fun x y => (x,y) ∈ G ∧ y ∈ R) s

omit [Fintype V] in
lemma positive_cut (G : Finset (V × V)) (s t : V)
    (live : Reach (fun x y => (x,y) ∈ G) s t) (R : Finset V) (sr : s ∈ R) (tr : t ∉ R) :
    0 < (out G R).card := by
  by_contra! h
  apply tr
  clear tr
  induction live with
  | root => exact sr
  | @step a b _ e ih =>
    by_contra ne
    exact h.not_gt (card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨e,ih,ne⟩⟩)

theorem binary_cut (G : Finset (V × V)) (s t : V) (ne : s ≠ t)
    (live : Reach (fun x y => (x,y) ∈ G) s t)
    (one : (fromV G s).card ≤ 1) (deg : ∀ x, (fromV G x).card ≤ 2) (k : ℕ) :
    ∃ U : Finset V, s ∈ U ∧ t ∉ U ∧ (out G U).card ≤ 2^k ∧
      ∀ R : Finset V, s ∈ R → t ∉ R → (out G R).card ≤ k+1 →
        ∀ x, inside G s R x → x ∈ U := by
  induction k with
  | zero =>
    obtain ⟨U,sub,tn,cap,far⟩ := farthest G t {s} (by simpa using ne.symm)
    have su := sub (mem_singleton_self s)
    have ss : out G {s} ⊆ fromV G s := fun e h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,mem_singleton.mp (mem_filter.mp h).2.1⟩
    refine ⟨U,su,tn,cap.trans ((card_le_card ss).trans one),?_⟩
    intro R sr tr h x path
    have xr : x ∈ R := by cases path with
                            | root => exact sr
                            | step _ e => exact e.2
    by_contra no
    have gt := far (U ∪ R) ⟨subset_union_left,fun f => no (f (mem_union_right _ xr))⟩
      (by simp [tn,tr])
    have pos := positive_cut G s t live (U ∩ R) (mem_inter.mpr ⟨su,sr⟩) (by simp [tn])
    have e := submod G U R
    omega
  | succ k ih =>
    obtain ⟨A,sa,ta,bd,old⟩ := ih
    obtain ⟨U,sub,tn,cap,far⟩ := farthest G t (expand G t A) (by simp [expand,ta])
    have au : A ⊆ U := fun _ h => sub (mem_union_left _ h)
    have su := au sa
    refine ⟨U,su,tn,cap.trans ((expand_cap G t A deg).trans
      (by rw [pow_succ]; exact Nat.mul_le_mul_right _ bd)),?_⟩
    intro R sr tr h x path
    by_contra no
    have xr : x ∈ R := by cases path with
                            | root => exact sr
                            | step _ e => exact e.2
    have gt := far (U ∪ R) ⟨subset_union_left,fun f => no (f (mem_union_right _ xr))⟩
      (by simp [tn,tr])
    have e := submod G U R
    have small : (out G (U ∩ R)).card ≤ k+1 := by omega
    have all := old (U ∩ R) (mem_inter.mpr ⟨su,sr⟩) (by simp [tn]) small
    have lift : inside G s (U ∩ R) x := by
      clear no xr
      induction path with
      | root => exact .root
      | @step a b _ eb ih =>
        have aa := all _ ih
        have bu : b ∈ U := by
          by_cases hb : b ∈ A
          · exact au hb
          have edge : (a,b) ∈ out G A := mem_filter.mpr ⟨eb.1,aa,hb⟩
          have bn : b ≠ t := fun eq => tr (eq ▸ eb.2)
          exact sub (mem_union_right _ (mem_erase.mpr ⟨bn,mem_image_of_mem _ edge⟩))
        exact .step ih ⟨eb.1,mem_inter.mpr ⟨bu,eb.2⟩⟩
    exact no (au (all _ lift))
#print axioms binary_cut
