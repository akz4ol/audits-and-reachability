import Union
namespace SpaceBound
open Finset
variable {n d : ℕ} (s : Fin n) (E : Fin d → Finset (Fin n × Fin n))
def exactAt (U : Finset (Fin n × Fin n)) :=
  ∀ j v, paths (E j) ∅ s v → paths (U ∩ E j) ∅ s v

lemma essential0 (U : Finset (Fin n × Fin n)) {e : Fin n × Fin n}
    (ok : exactAt s E U) (fail : ¬ exactAt s E (U.erase e)) :
    ∃ j, paths (U ∩ E j) ∅ s e.2 ∧ ¬ paths (U.erase e ∩ E j) ∅ s e.2 := by
  unfold exactAt at fail
  push Not at fail
  obtain ⟨j,x,hx,bad⟩ := fail
  have transfer : ∀ y, paths (U ∩ E j) ∅ s y → paths (U.erase e ∩ E j) ∅ s y ∨
      (paths (U ∩ E j) ∅ s e.2 ∧ ¬ paths (U.erase e ∩ E j) ∅ s e.2) := by
    intro y h
    induction h with
    | root => exact .inl .root
    | @step a b prev edge ih =>
      rcases ih with p|done
      · by_cases eq : (a,b) = e
        · subst e
          by_cases already : paths (U.erase (a,b) ∩ E j) ∅ s b
          · exact .inl already
          exact .inr ⟨.step prev edge,already⟩
        obtain ⟨u,v⟩ := mem_inter.mp edge.1
        exact .inl (.step p ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨eq,u⟩,v⟩,edge.2⟩)
      exact .inr done
  exact ⟨j,(transfer x (ok j x hx)).resolve_left bad⟩

lemma only_one (U T : Finset (Fin n × Fin n)) (a b v : Fin n)
    (r : paths (U ∩ T) ∅ s v)
    (noa : ¬ paths (U.erase (a,v) ∩ T) ∅ s v)
    (nob : ¬ paths (U.erase (b,v) ∩ T) ∅ s v) : a = b := by
  by_contra ne
  have all : ∀ x, paths (U ∩ T) ∅ s x →
      paths (U.erase (a,v) ∩ T) ∅ s x ∧ paths (U.erase (b,v) ∩ T) ∅ s x := by
    intro x h
    induction h with
    | root => exact ⟨.root,.root⟩
    | @step y z _ edge ih =>
      obtain ⟨u,t⟩ := mem_inter.mp edge.1
      have one (c : Fin n) (p : paths (U.erase (c,v) ∩ T) ∅ s y)
          (e : (y,z) ≠ (c,v)) : paths (U.erase (c,v) ∩ T) ∅ s z :=
        .step p ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨e,u⟩,t⟩,edge.2⟩
      by_cases h : z = v
      · subst z
        by_cases g : y = a
        · subst y; exact (nob (one b ih.2 (by simp [ne]))).elim
        exact (noa (one a ih.1 (by simp [g]))).elim
      exact ⟨one a ih.1 (by simp [h]),one b ih.2 (by simp [h])⟩
  exact noa (all v r).1

theorem no_failure (nested : ∀ i j, i ≤ j → E j ⊆ E i) :
    ∃ U : Finset (Fin n × Fin n), U.card ≤ n-1 ∧ exactAt s E U := by
  classical
  obtain ⟨U,hu,least⟩ := exists_min_image (univ.filter (exactAt s E)) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,by intro j x h; simpa using h⟩⟩
  have ok := (mem_filter.mp hu).2
  have wit (e) (he : e ∈ U) := essential0 s E U ok (e := e) (fun h =>
    (card_erase_lt_of_mem he).not_ge (least _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have inj : Set.InjOn Prod.snd (U : Set (Fin n × Fin n)) := by
    rintro ⟨a,v⟩ ha ⟨b,w⟩ hb eq
    change v = w at eq
    subst w
    obtain ⟨i,ri,ni⟩ := wit (a,v) ha
    obtain ⟨j,rj,nj⟩ := wit (b,v) hb
    refine Prod.ext ?_ rfl
    rcases le_total i j with h|h
    · exact only_one s U (E j) a b v rj
        (fun p => ni (paths_mono (fun _ e => mem_inter.mpr ⟨(mem_inter.mp e).1,nested i j h (mem_inter.mp e).2⟩) p)) nj
    · exact only_one s U (E i) a b v ri ni
        (fun p => nj (paths_mono (fun _ e => mem_inter.mpr ⟨(mem_inter.mp e).1,nested j i h (mem_inter.mp e).2⟩) p))
  refine ⟨U,?_,ok⟩
  have sub : U.image Prod.snd ⊆ univ.erase s := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨_,_,no⟩ := wit e he
    exact mem_erase.mpr ⟨fun eq => no (eq.symm ▸ Oracle.Reach.root),mem_univ _⟩
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  exact b
#print axioms no_failure
