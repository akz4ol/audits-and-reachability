import Imports

namespace Oracle
variable {V : Type} (E : V → V → Prop) (s u v : V)

inductive Reach (E : V → V → Prop) (s : V) : V → Prop
| root : Reach E s s
| step {a b : V} : Reach E s a → E a b → Reach E s b

def deleted : V → V → Prop := fun a b => E a b ∧ (a,b) ≠ (u,v)

/-- No path avoiding v, including the endpoint and source, reaches x. -/
def Avoid (x : V) : Prop := s ≠ v ∧ Reach (fun a b => E a b ∧ b ≠ v) s x

def Outside (a : V) : Prop := E a v ∧ Avoid E s v a

lemma avoid_mono {x : V} (P : Avoid E s v x) : Reach (deleted E u v) s x := by
  obtain ⟨_,h⟩ := P
  induction h with
  | root => exact .root
  | step _ e ih =>
    exact .step ih ⟨e.1,fun he => e.2 (congrArg Prod.snd he)⟩

lemma reachable_v {x : V} (P : Reach E s x) (D : ¬ Avoid E s v x) :
    Reach E s v := by
  by_cases eq : s = v
  · rw [eq]; exact .root
  induction P with
  | root => exact False.elim (D ⟨eq,.root⟩)
  | @step a b h e ih =>
    by_cases hb : b = v
    · subst b; exact .step h e
    apply ih
    exact fun A => D ⟨eq,.step A.2 ⟨e,hb⟩⟩

lemma bypass {x : V} (P : Reach E s x) (pv : Reach (deleted E u v) s v) :
    Reach (deleted E u v) s x := by
  induction P with
  | root => exact .root
  | @step a b _ e ih =>
    by_cases hb : b = v
    · subst b; exact pv
    exact .step ih ⟨e,fun eq => hb (congrArg Prod.snd eq)⟩

/-- Characterization of vertices disconnected by deleting the named edge. -/
theorem disconnected {x : V} (P : Reach E s x) :
    ¬ Reach (deleted E u v) s x ↔
    v ≠ s ∧ Reach E s v ∧ (∀ a, Outside E s v a ↔ a = u) ∧ ¬ Avoid E s v x := by
  constructor
  · intro loss
    have D : ¬ Avoid E s v x := fun h => loss (avoid_mono E s u v h)
    have pv := reachable_v E s v P D
    have fail : ¬ Reach (deleted E u v) s v := fun h => loss (bypass E s u v P h)
    have ne : v ≠ s := fun h => fail (h.symm ▸ (Reach.root : Reach (deleted E u v) s s))
    have unique : ∀ a, Outside E s v a → a = u := by
      intro a out
      by_contra no
      exact fail (.step (avoid_mono E s u v out.2)
        ⟨out.1, fun h => no (congrArg Prod.fst h)⟩)
    have first : ∀ y, Reach E s y → Avoid E s v y ∨ ∃ a, Outside E s v a := by
      intro y p
      induction p with
      | root => exact .inl ⟨ne.symm,.root⟩
      | @step a b _ e ih =>
        rcases ih with pre|done
        · by_cases hb : b = v
          · subst b; exact .inr ⟨a,e,pre⟩
          exact .inl ⟨ne.symm,.step pre.2 ⟨e,hb⟩⟩
        exact .inr done
    have outu : Outside E s v u := by
      rcases first v pv with pre|⟨a,h⟩
      · exact False.elim (fail (avoid_mono E s u v pre))
      exact unique a h ▸ h
    exact ⟨ne,pv,fun a => ⟨unique a,fun eq => eq.symm ▸ outu⟩,D⟩
  · rintro ⟨ne,_,unique,D⟩ h
    apply D
    clear P D
    induction h with
    | root => exact ⟨ne.symm,.root⟩
    | @step a b _ e ih =>
      by_cases hb : b = v
      · subst b
        have eq := (unique a).mp ⟨e.1,ih⟩
        exact False.elim (e.2 (by rw [eq]))
      exact ⟨ne.symm,.step ih.2 ⟨e.1,hb⟩⟩
end Oracle
#print axioms Oracle.disconnected
