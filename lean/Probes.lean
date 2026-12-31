import OracleIndex
import Union
namespace Oracle
variable {n d : ℕ}
abbrev Address (n d : ℕ) := Fin d × Fin n × Fin 5

def accesses (j : Fin d) (_u v x : Fin n) : Fin 5 → Address n d :=
  fun i => (j, if i = 0 ∨ i = 2 then x else v, i)

def answer (u : Fin n) (r : Fin 5 → Fin (n+1)) :=
  (r 0).val = 1 ∧ ¬ ((r 1).val = u.val+1 ∧ r 3 ≤ r 2 ∧ r 2 < r 4)

def store (I : Index (Fin n)) (x : Fin n) (i : Fin 5) : Fin (n+1) :=
  if i = 0 then ⟨if I.reached x then 1 else 0, by have hx := x.isLt; split <;> omega⟩
  else if i = 1 then (I.parent x).elim 0 Fin.succ
  else if i = 2 then ⟨(I.rank x).val, by simpa using (I.rank x).isLt⟩
  else if i = 3 then ⟨(I.lo x).val, by simpa using (I.lo x).isLt⟩
  else ⟨(I.hi x).val, by simpa using (I.hi x).isLt⟩

theorem five_reads (E : Fin d → Fin n → Fin n → Prop) (s : Fin n) :
    Fintype.card (Address n d) = d*(n*5) ∧
    ∃ M : Address n d → Fin (n+1), ∀ j u v x,
      answer u (M ∘ accesses j u v x) ↔ Reach (deleted (E j) u v) s x := by
  refine ⟨by simp [Address],?_⟩
  choose I h using fun j => index_correct (E j) s
  refine ⟨fun a => store (I a.1) a.2.1 a.2.2,?_⟩
  intro j u v x
  rw [← (h j).2 u v x]
  cases er : (I j).reached x <;> cases ep : (I j).parent v <;>
    simp [answer, Function.comp, accesses, store, query, er, ep, Option.elim]
  simp only [Fin.le_def, Fin.ext_iff]
#print axioms five_reads

open Finset SpaceBound
theorem star_lower (s : Fin n) (U : Finset (Fin n × Fin n))
    (ok : ∀ x : Fin n, paths ((univ.erase s).image (fun v => (s,v))) ∅ s x →
      paths (U ∩ ((univ.erase s).image (fun v => (s,v)))) ∅ s x) :
    n-1 ≤ U.card := by
  have sub : univ.erase s ⊆ U.image Prod.snd := by
    intro x hx
    have a := ok x (.step .root ⟨mem_image_of_mem _ hx,by simp⟩)
    cases a with
    | root => exact ((mem_erase.mp hx).1 rfl).elim
    | step _ e => exact mem_image_of_mem Prod.snd (mem_inter.mp e.1).1
  simpa using (card_le_card sub).trans card_image_le
#print axioms star_lower
