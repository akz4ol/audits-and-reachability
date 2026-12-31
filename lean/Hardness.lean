import Concrete
namespace Audit
open Finset Classical
noncomputable section
variable {k n : ℕ}
abbrev Items (k n : ℕ) := Token (Fin k) (Link k n) (arcList n).tail
def count (k n : ℕ) := Fintype.card (Items k n)
abbrev Families (k n : ℕ) := Pad (Items k n) (count k n)
def output (A : Input k n) : Instance (Dim (Fin k)) (count k n) (Families k n) :=
  let G := links A
  construct (count k n) (matrix (par n 0) (arcList n).tail G cap (tau G))
    (Dnat n G.card (Dim (Fin k)) (count k n)) (low G) (high G)

set_option maxHeartbeats 1600000 in
theorem multicolored (A : Input k n) :
    (output A).legal ∧ (clique A ↔ (output A).accepts) := by
  let G := links A
  let m := count k n
  let r := Dim (Fin k)
  let D := Dnat n G.card r m
  have eq : (D:ℝ) = precision G r m := integral G r m
  obtain ⟨hd,_,hk⟩ := precision_ok G r m
  rw [← eq] at hd hk
  have mr : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨.inl ()⟩
  have rr : 1 ≤ r := by unfold r; rw [dim_eq]; omega
  have p : (D:ℝ)*(k+1) ≤ Pnat m r D := by
    unfold Pnat r
    push_cast
    exact scale_P hd
  have ku := (K_limit G hd).trans (add_le_add_left (pow_le_pow_left₀
    (by positivity) p 2) 1)
  have bd := matrix_bound (par n 0) (arcList n).tail G cap cap_sq (tau G) (tau_small G).1.le (tau_small G).2.1
  have h := construct_ok _ D (low G) (high G) rr mr (by exact_mod_cast hd) bd hk ku
  refine ⟨h.1,(clique_to_audit A).trans (Iff.trans ?_ h.2.symm)⟩
  rw [eq]
  exact Iff.rfl

abbrev Graph (n : ℕ) := Fin (n+1) → Fin (n+1) → Bool
def hasClique (g : Graph n) (k : ℕ) :=
  ∃ f : Fin k → Fin (n+1), Function.Injective f ∧ ∀ i j, i ≠ j → g (f i) (f j) = true
def copies (g : Graph n) (k : ℕ) : Input k n :=
  fun _ x y => decide (x ≠ y) && g x y && g y x
lemma copies_correct (g : Graph n) (k : ℕ) : hasClique g k ↔ clique (copies g k) := by
  constructor
  · rintro ⟨f,inj,e⟩
    refine ⟨f,fun p => ?_⟩
    simp [copies,inj.ne p.property.ne,e _ _ p.property.ne,e _ _ p.property.ne.symm]
  · rintro ⟨f,h⟩
    have a (i j : Fin k) (lt : i < j) : f i ≠ f j ∧ g (f i) (f j) = true ∧ g (f j) (f i) = true := by
      simpa [copies,and_assoc] using h ⟨(i,j),lt⟩
    refine ⟨f,?_,?_⟩
    · intro i j he
      exact le_antisymm (le_of_not_gt fun h => (a j i h).1 he.symm)
        (le_of_not_gt fun h => (a i j h).1 he)
    · intro i j ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact (a i j lt).2.1
      · exact (a j i lt).2.2

theorem graph_reduction (g : Graph n) (k : ℕ) :
    (output (copies g k)).legal ∧ (hasClique g k ↔ (output (copies g k)).accepts) ∧
    2*Dim (Fin k)+1 = 4*k+3 :=
  ⟨(multicolored _).1,(copies_correct g k).trans (multicolored _).2,plan_count k⟩
#print axioms multicolored
#print axioms graph_reduction
