import Population
import Dominator
namespace SpaceBound
open Finset
variable {Vtx : Type} [DecidableEq Vtx] {k n d : ℕ}

def paths (S F : Finset (Vtx × Vtx)) (s v : Vtx) :=
  Oracle.Reach (fun x y => (x,y) ∈ S ∧ (x,y) ∉ F) s v
omit [DecidableEq Vtx] in
lemma paths_mono {S T F : Finset (Vtx × Vtx)} {s v} (sub : S ⊆ T) (h : paths S F s v) :
    paths T F s v := by
  induction h with
  | root => exact .root
  | step _ e ih => exact .step ih ⟨sub e.1,e.2⟩

-- The static result is an explicit premise. The finite union and query transfer are proved.
theorem nested_union (E : Fin d → Finset (Vtx × Vtx)) (s : Vtx)
    (static : ∀ j, ∃ H : Finset (Vtx × Vtx), H ⊆ E j ∧ H.card ≤ 2^k*n ∧
      ∀ F : Finset (Vtx × Vtx), F.card ≤ k → ∀ v, paths (E j) F s v → paths H F s v) :
    ∃ U : Finset (Vtx × Vtx), U.card ≤ n*(2^k*d) ∧
      ∀ j (F : Finset (Vtx × Vtx)), F.card ≤ k → ∀ v,
        paths (U ∩ E j) F s v ↔ paths (E j) F s v := by
  choose H sub cap ok using static
  refine ⟨univ.biUnion H,?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun j _ => cap j)).trans
    simp; exact le_of_eq (by ring)
  · intro j F hf v
    refine ⟨paths_mono inter_subset_right,fun h => paths_mono ?_ (ok j F hf v h)⟩
    intro e he
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,he⟩,sub j he⟩

-- Any nested family of snapshots has a single last-active-level representation.
open Classical
noncomputable def weight {A : Type} (E : Fin d → A → Prop) (a : A) :=
  (univ.filter (fun j => E j a)).sup (fun j => j.val+1)
lemma snapshot {A : Type} (E : Fin d → A → Prop)
    (nested : ∀ i j, i ≤ j → ∀ a, E j a → E i a) (i : Fin d) (a : A) :
    i.val < weight E a ↔ E i a := by
  unfold weight
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨j,h,lt⟩
    exact nested i j (show i.val ≤ j.val by omega) a (mem_filter.mp h).2
  · intro h
    exact ⟨i,by simp [h],by simp⟩

variable {b t l : ℕ}
lemma edge_mono {p : ℕ} {E F : Exits b t} (sub : ∀ u i v, E u i v → F u i v)
    {x y} (h : Edge k p E x y) : Edge k p F x y := by
  cases h with
  | descend _ _ h1 h2 => exact .descend _ _ h1 h2
  | step _ _ h1 => exact .step _ _ h1
  | finish _ _ _ e => exact .finish _ _ _ (sub _ _ _ e)

theorem block_weight (x : Family b t d l) (k p : ℕ) (j : Fin d) (a : V b t × V b t) :
    j.val < weight (fun i (e : V b t × V b t) => Edge k p (blocks x i) e.1 e.2) a ↔
      Edge k p (blocks x j) a.1 a.2 := by
  apply snapshot
  intro i j le e
  apply edge_mono
  rintro u h v ⟨z,hz,eq⟩
  exact ⟨z,le.trans hz,eq⟩

theorem optional_weight (x : Cells b t d → Bool) (k : ℕ) (j : Fin d) (a : V b t × V b t) :
    j.val < weight (fun i (e : V b t × V b t) => Edge k (d-1) (choices x i) e.1 e.2) a ↔
      Edge k (d-1) (choices x j) a.1 a.2 := by
  apply snapshot
  intro i j le e
  apply edge_mono
  rintro u h v ⟨z,hz,eq⟩
  exact ⟨z,le.trans hz,eq⟩
#print axioms nested_union
#print axioms block_weight
#print axioms optional_weight
