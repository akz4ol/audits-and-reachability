import Reduction
namespace Audit
variable {H : Type} {m r : ℕ}
abbrev Pad (H : Type) (m : ℕ) := H ⊕ Fin m
def keep : Pad H m → Option H := Sum.elim some (fun _ => none)
def padded (a : Fin r → H → ℤ) (j : Fin r) : Pad H m → ℤ :=
  Sum.elim (a j) (fun _ => 0)
def value (a : Fin r → H → ℤ) (xs : List H) := ∑ j, ((xs.map (a j)).sum)^2
variable [DecidableEq H]
lemma project (a : Fin r → H → ℤ) (xs : List (Pad H m)) :
    normInt (padded a) (levels xs) = value a (xs.filterMap keep) := by
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    cases z <;> simp only [levels,List.map_cons,List.sum_cons,ih] <;> simp [keep,padded,List.filterMap_cons]
lemma pad_iff [Fintype H] (card : Fintype.card H = m) (a : Fin r → H → ℤ) (K : ℤ) :
    (∃ xs : List H, xs.Nodup ∧ K ≤ value a xs) ↔
    ∃ ys : List (Pad H m), ys.length = m ∧ ys.Nodup ∧ K ≤ normInt (padded a) (levels ys) := by
  constructor
  · rintro ⟨xs,h,k⟩
    let ds := (List.finRange m).take (m-xs.length)
    have d : ds.Nodup := (List.nodup_finRange m).sublist (List.take_sublist _ _)
    have dl : ds.length = m-xs.length := by simp [ds]
    have le := h.length_le_card
    let ys : List (Pad H m) := xs.map Sum.inl ++ ds.map Sum.inr
    refine ⟨ys,by simp [ys,dl]; omega,?_,?_⟩
    · rw [List.nodup_append]
      exact ⟨h.map Sum.inl_injective,d.map Sum.inr_injective,by simp⟩
    · rw [project]
      have e : ys.filterMap keep = xs := by
        simp [ys,List.filterMap_map,Function.comp_def,keep]
      rw [e]
      exact k
  · rintro ⟨ys,_,h,k⟩
    rw [project] at k
    refine ⟨_,List.Nodup.filterMap ?_ h,k⟩
    intro x y z
    cases x <;> cases y <;> simp [keep]; grind

theorem subset_to_risk [Fintype H] (card : Fintype.card H = m)
    {P c T : ℝ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : 1 ≤ P)
    (hc : c = 1000*(r+1)*(m+1)^4*P^4) (ht : T = 2*m*c)
    (a : Fin r → H → ℤ) (b : Pad H m → ℝ)
    (hb : ∀ h, b h = ∑ j, (padded a j h : ℝ)^2)
    (ba : ∀ j (h : Pad H m), |(padded a j h:ℝ)| + m ≤ P)
    (bb : ∀ h, |b h| + m ≤ P)
    (K : ℤ) (hk : 1 ≤ K) :
    let Z := 2*(r:ℝ)+1/T
    let β := (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m)
    (∃ xs : List H, xs.Nodup ∧ K ≤ value a xs) ↔
    ∃ ys : List (Pad H m), ys.length = m ∧ β ≤ risk T c (padded a) b ys := by
  dsimp only
  rw [pad_iff card]
  obtain ⟨cp,tp,_⟩ := constants (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (by exact_mod_cast hr : (1:ℝ) ≤ r) hp hc ht
  apply exists_congr
  intro ys
  apply and_congr_right
  intro len
  rw [(reduction hm hr hp hc ht (padded a) b hb ba bb K hk ys len).1,
    div_le_iff₀ (by positivity),← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  ring_nf
#print axioms subset_to_risk
