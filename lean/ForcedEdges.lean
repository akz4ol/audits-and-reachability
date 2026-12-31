import Union
namespace SpaceBound
open Finset V
variable {k b t d : ℕ}

def terminalArc (k : ℕ) (a : Cells b t d) : V b t × V b t :=
  (place k a.1.1 a.2.val,sink a.1.2)

lemma terminal_inj (k : ℕ) : Function.Injective (terminalArc (b := b) (t := t) (d := d) k) := by
  rintro ⟨⟨u,v⟩,⟨i,hi⟩⟩ ⟨⟨w,z⟩,⟨j,hj⟩⟩ e
  cases i <;> cases j <;> simp [terminalArc,place] at e ⊢ <;> aesop

def via (k p : ℕ) (E : Exits b t) (U F : Failure b t) :=
  Oracle.Reach (fun u v => Edge k p E u v ∧ (u,v) ∈ U ∧ (u,v) ∉ F) (branch 0 0)

lemma erase_choice (U F : Failure b t) (a : Cells b t d) (j : Fin d)
    (absent : terminalArc k a ∉ U) {y : V b t}
    (h : via k (d-1) (choices (fun _ => true) j) U F y) :
    Reach k (d-1) (choices (fun i => decide (i ≠ a)) j) F y := by
  induction h with
  | root => exact .start
  | step _ e ih =>
    refine .next ih ?_ e.2.2
    have keep := e.2.1
    cases e.1 with
    | descend i y l h => exact .descend i y l h
    | step v i l => exact .step v i l
    | finish v i w eq =>
      obtain ⟨r,jr,rfl,_⟩ := eq
      apply Edge.finish
      refine ⟨r,jr,rfl,decide_eq_true ?_⟩
      intro he
      subst a
      exact absent keep

theorem forced_arcs (size : b = 2^k) (U : Failure b t)
    (pres : ∀ j : Fin d, ∀ F : Failure b t, F.card ≤ k+1 → ∀ v,
      Reach k (d-1) (choices (fun _ => true) j) F (sink v) →
      via k (d-1) (choices (fun _ => true) j) U F (sink v)) :
    b*t*d ≤ U.card := by
  have all : univ.image (terminalArc (b := b) (t := t) (d := d) k) ⊆ U := by
    intro e he
    obtain ⟨⟨⟨u,v⟩,j⟩,_,rfl⟩ := mem_image.mp he
    by_contra miss
    have path := pres j (cuts k (d-1) u j.val) (budget _ _) v
      ((graph_cut size _ _ _ _).mpr ⟨j.val,(Threshold.prefix_iff _ _).mpr
      ⟨by omega,le_rfl⟩,j,le_rfl,rfl,rfl⟩)
    have h := erase_choice U _ ((u,v),j) j miss path
    obtain ⟨i,pre,r,jr,rfl,neq⟩ := (graph_cut size _ _ _ _).mp h
    have bound := ((Threshold.prefix_iff _ _).mp pre).2
    have eq : j = r := by omega
    subst r
    simp at neq
  have h := card_le_card all
  rw [card_image_of_injective _ (terminal_inj k)] at h
  simpa [Cells] using h
#print axioms forced_arcs

theorem extremal_parameters (n k d : ℕ) (hn : 4 ≤ n) (hd : 1 ≤ d) :
    ∃ j a t : ℕ, j ≤ k ∧ 1 ≤ a ∧ a ≤ d ∧ 2*(2^j)+2^j*(a-1)+t ≤ n ∧
      n * min n (2^(k+1)*d) ≤ 16*(2^j*t*a) := by
  let j := min k (Nat.log 2 (n/4))
  let b := 2^j
  have bp : 0 < b := by unfold b; positivity
  have upper : b ≤ n/4 := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (min_le_right k _)).trans (Nat.pow_log_le_self _ (by omega))
  let a := min d (n/(4*b))
  have ap : 1 ≤ a := le_min hd ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have ab := (Nat.le_div_iff_mul_le (by omega : 0 < 4*b)).mp (show a ≤ n/(4*b) from min_le_right _ _)
  have fit : 2*b+b*(a-1) ≤ n/2 := by
    rw [Nat.mul_sub,Nat.mul_one]
    have t : b ≤ b*a := by simpa using Nat.mul_le_mul_left b ap
    have : 4*(b*a) ≤ n := by linarith
    omega
  have cap : min n (2^(k+1)*d) ≤ 8*(b*a) := by
    by_cases low : a = d
    · by_cases eq : j = k
      · apply (min_le_right _ _).trans
        rw [pow_succ,← eq,← low]
        change b*2*a ≤ _
        linarith [Nat.zero_le (b*a)]
      · have ej : j = Nat.log 2 (n/4) := by unfold j at *; omega
        have z := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/4)
        rw [← ej,pow_succ] at z
        change n/4 < b*2 at z
        have : b ≤ b*a := by simpa using Nat.mul_le_mul_left b ap
        omega
    · have h : a = n/(4*b) := by unfold a at *; omega
      have z := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*b)).mp (show n/(4*b) < a+1 by omega)
      have : b ≤ b*a := by simpa using Nat.mul_le_mul_left b ap
      apply (min_le_left _ _).trans
      linarith
  refine ⟨j,a,n-n/2,min_le_left _ _,ap,min_le_left _ _,by change 2*b+b*(a-1)+_ ≤ n; omega,?_⟩
  apply (Nat.mul_le_mul_left n cap).trans
  change _ ≤ 16*(b*(n-n/2)*a)
  have eq : n ≤ 2*(n-n/2) := by omega
  linarith [Nat.mul_le_mul_right (b*a) eq]
#print axioms extremal_parameters
