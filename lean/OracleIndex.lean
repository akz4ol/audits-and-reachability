import Dominator
import Mathlib.Data.Finset.Max
namespace Oracle
open Finset Classical
variable {A : Type}
def nestedFamily (D : A → Finset A) :=
  ∀ i j x, x ∈ D i → x ∈ D j → D i ⊆ D j ∨ D j ⊆ D i

def arrange (D : A → Finset A) (U : Finset A) :=
  ∃ f : A → ℕ, (∀ x ∈ U, f x < U.card) ∧
    ∀ i, D i ⊆ U → ∀ x ∈ D i, ∀ y ∈ U, ∀ z ∈ D i, f x ≤ f y → f y ≤ f z → y ∈ D i

theorem order_exists [Fintype A] (D : A → Finset A) (lam : nestedFamily D) (U : Finset A) :
    arrange D U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    let T := univ.filter fun i => (D i).Nonempty ∧ D i ⊂ U
    by_cases ht : T.Nonempty
    · obtain ⟨j,hj,best⟩ := exists_max_image T (fun i => (D i).card) ht
      obtain ⟨ne,su⟩ := (mem_filter.mp hj).2
      have smaller : U \ D j ⊂ U := by
        refine ⟨sdiff_subset,?_⟩
        obtain ⟨x,hx⟩ := ne
        exact fun h => (mem_sdiff.mp (h (su.1 hx))).2 hx
      obtain ⟨f,fs,fi⟩ := ih _ su
      obtain ⟨g,gs,gi⟩ := ih _ smaller
      have less := card_lt_card su
      refine ⟨fun x => if x ∈ D j then f x else (D j).card + g x,?_,?_⟩
      · intro x hx
        dsimp only
        split
        · exact (fs _ ‹_›).trans less
        · rename_i hn
          have b := gs _ (mem_sdiff.mpr ⟨hx,hn⟩)
          rw [card_sdiff_of_subset su.1] at b
          omega
      intro i sub x hx y hy z hz le ge
      dsimp only at le ge
      by_cases eq : U ⊆ D i
      · exact eq hy
      by_cases touch : ∃ a, a ∈ D i ∧ a ∈ D j
      · obtain ⟨a,ai,aj⟩ := touch
        have ij : D i ⊆ D j := by
          rcases lam i j a ai aj with s|s
          · exact s
          · have r := best i (mem_filter.mpr ⟨mem_univ _,⟨x,hx⟩,sub,eq⟩)
            exact (eq_of_subset_of_card_le s r).symm.subset
        have yj : y ∈ D j := by
          by_contra out
          rw [if_neg out,if_pos (ij hz)] at ge
          have := fs z (ij hz)
          omega
        rw [if_pos (ij hx),if_pos yj] at le
        rw [if_pos yj,if_pos (ij hz)] at ge
        exact fi i ij x hx y yj z hz le ge
      · have away : ∀ a ∈ D i, a ∉ D j := fun a ha h => touch ⟨a,ha,h⟩
        have yj : y ∉ D j := by
          intro h
          rw [if_neg (away _ hx),if_pos h] at le
          have := fs y h
          omega
        rw [if_neg (away _ hx),if_neg yj] at le
        rw [if_neg yj,if_neg (away _ hz)] at ge
        exact gi i (fun a ha => mem_sdiff.mpr ⟨sub ha,away a ha⟩)
          x hx y (mem_sdiff.mpr ⟨hy,yj⟩) z hz (by omega) (by omega)
    · refine ⟨fun _ => 0,fun x hx => card_pos.mpr ⟨x,hx⟩,?_⟩
      intro i sub x hx y hy _ _ _ _
      by_contra hn
      exact ht ⟨i,mem_filter.mpr ⟨mem_univ _,⟨x,hx⟩,sub,fun h => hn (h hy)⟩⟩

theorem intervals [Fintype A] (D : A → Finset A) (lam : nestedFamily D) :
    ∃ f lo hi : A → ℕ, (∀ x, f x < Fintype.card A) ∧
      (∀ i, lo i ≤ Fintype.card A ∧ hi i ≤ Fintype.card A) ∧
      ∀ i x, x ∈ D i ↔ lo i ≤ f x ∧ f x < hi i := by
  obtain ⟨f,fs,fi⟩ := order_exists D lam univ
  have lim (x) : f x < Fintype.card A := by simpa using fs x (mem_univ x)
  have ex (i : A) : ∃ l h : ℕ, (l ≤ Fintype.card A ∧ h ≤ Fintype.card A) ∧
      ∀ x, x ∈ D i ↔ l ≤ f x ∧ f x < h := by
    by_cases ne : (D i).Nonempty
    · obtain ⟨x,hx,xm⟩ := exists_min_image _ f ne
      obtain ⟨z,hz,zm⟩ := exists_max_image _ f ne
      exact ⟨f x,f z+1,⟨(lim x).le,lim z⟩,fun y =>
        ⟨fun h => ⟨xm _ h,Nat.lt_succ_of_le (zm _ h)⟩,
        fun h => fi i (subset_univ _) x hx y (mem_univ _) z hz h.1 (Nat.le_of_lt_succ h.2)⟩⟩
    · exact ⟨0,0,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  choose lo hi h using ex
  exact ⟨f,lo,hi,lim,fun i => (h i).1,fun i => (h i).2⟩
#print axioms intervals
end Oracle
namespace Oracle
open Finset Classical
noncomputable section
variable {A : Type} (E : A → A → Prop) (s : A)

lemma avoid_step {u a b : A} (p : Avoid E s u a) (e : E a b) (ne : b ≠ u) :
    Avoid E s u b := ⟨p.1,.step p.2 ⟨e,ne⟩⟩

lemma transfer_avoid {u v x : A} (no : ¬ Avoid E s u v) (p : Avoid E s u x) :
    Avoid E s v x := by
  obtain ⟨ns,r⟩ := p
  induction r with
  | root =>
    have sv : s ≠ v := by
      intro eq; subst v; exact no ⟨ns,.root⟩
    exact ⟨sv,.root⟩
  | @step a b prev e ih =>
    apply avoid_step E s ih e.1
    intro h; subst b; exact no ⟨ns,.step prev e⟩

lemma comparable {u v x : A} (p : Reach E s x) (hu : ¬ Avoid E s u x)
    (hv : ¬ Avoid E s v x) : (¬ Avoid E s u v) ∨ (¬ Avoid E s v u) := by
  by_contra! h
  have either : Avoid E s u x ∨ Avoid E s v x := by
    clear hu hv
    induction p with
    | root => exact .inl ⟨h.1.1,.root⟩
    | @step a b _ e ih =>
      by_cases bu : b = u
      · subst b; exact .inr h.2
      by_cases bv : b = v
      · subst b; exact .inl h.1
      exact ih.imp (fun g => avoid_step E s g e bu) (fun g => avoid_step E s g e bv)
  exact either.elim hu hv

variable [Fintype A]
def desc (v : A) := univ.filter fun x => Reach E s x ∧ ¬ Avoid E s v x
theorem desc_laminar : nestedFamily (desc E s) := by
  intro u v x xu xv
  simp only [desc,mem_filter,mem_univ,true_and] at xu xv
  rcases comparable E s xu.1 xu.2 xv.2 with h|h
  · right
    intro y hy
    simp only [desc,mem_filter,mem_univ,true_and] at hy ⊢
    exact ⟨hy.1,fun p => hy.2 (transfer_avoid E s h p)⟩
  · left
    intro y hy
    simp only [desc,mem_filter,mem_univ,true_and] at hy ⊢
    exact ⟨hy.1,fun p => hy.2 (transfer_avoid E s h p)⟩

structure Index (V : Type) [Fintype V] where
  reached : V → Bool
  parent : V → Option V
  rank : V → Fin (Fintype.card V + 1)
  lo : V → Fin (Fintype.card V + 1)
  hi : V → Fin (Fintype.card V + 1)

def query (I : Index A) (u v x : A) :=
  I.reached x = true ∧ ¬ (I.parent v = some u ∧ I.lo v ≤ I.rank x ∧ I.rank x < I.hi v)

theorem index_correct : ∃ I : Index A, (∀ x, I.reached x = true ↔ Reach E s x) ∧
    ∀ u v x, query I u v x ↔ Reach (deleted E u v) s x := by
  obtain ⟨f,l,h,bf,blh,iv⟩ := intervals _ (desc_laminar E s)
  let P (v u : A) := v ≠ s ∧ Reach E s v ∧ ∀ a, Outside E s v a ↔ a = u
  have encode (v : A) : ∃ p : Option A, ∀ u, p = some u ↔ P v u := by
    by_cases ex : ∃ u, P v u
    · obtain ⟨a,ha⟩ := ex
      refine ⟨some a,fun u => ⟨fun e => (Option.some.inj e) ▸ ha,fun hu => ?_⟩⟩
      exact congrArg some ((hu.2.2 a).mp ((ha.2.2 a).mpr rfl))
    exact ⟨none,fun u => ⟨by simp,fun hu => (ex ⟨u,hu⟩).elim⟩⟩
  choose par hp using encode
  let I : Index A := ⟨fun x => decide (Reach E s x),par,
    fun x => ⟨f x,(bf x).trans (Nat.lt_succ_self _)⟩,
    fun x => ⟨l x,Nat.lt_succ_of_le (blh x).1⟩,
    fun x => ⟨h x,Nat.lt_succ_of_le (blh x).2⟩⟩
  refine ⟨I,by simp [I],?_⟩
  intro u v x
  change (decide (Reach E s x) = true ∧ ¬(par v = some u ∧ l v ≤ f x ∧ f x < h v)) ↔ _
  rw [decide_eq_true_eq,hp,← iv]
  simp only [desc,mem_filter,mem_univ,true_and,P]
  by_cases r : Reach E s x
  · have z := disconnected E s u v r
    tauto
  · have nr : ¬ Reach (deleted E u v) s x := by
      intro bad
      apply r
      clear r
      induction bad with
      | root => exact .root
      | step _ e ih => exact .step ih e.1
    simp [r,nr]
#print axioms index_correct
