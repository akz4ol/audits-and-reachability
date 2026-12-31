import Emit
namespace Audit.Code
open Classical
noncomputable section
variable {n k : ℕ}

def emit (A : Input k n) : Instance (Dim (Fin k)) (count k n) (Families k n) :=
  let r := Dim (Fin k)
  let m := count k n
  let e := (links A).card
  let c := Cnat m r (Dnat n e r m)
  ⟨2*m*c,c,thresholdInt n k e r m (Fintype.card (Pair k)),
    padded (fun j h => entry A e r m ((Fintype.equivFin (Ax (Fin k))).symm j) h)⟩

theorem emit_eq (A : Input k n) : emit A = output A := by
  have mat : (padded (m := count k n) (fun j h =>
      entry A (links A).card (Dim (Fin k)) (count k n)
        ((Fintype.equivFin (Ax (Fin k))).symm j) h)) = (output A).a := by
    funext j h
    cases h with
    | inl h =>
      change entry A _ _ _ _ h = _
      rw [entry_correct]
      simp [idx]
    | inr => rfl
  unfold emit
  dsimp only
  rw [mat,threshold_correct]
  rfl

theorem rational_reduction (g : Graph n) (k : ℕ) :
    let x := emit (copies g k)
    x.legal ∧ (hasClique g k ↔ x.accepts) ∧
    2*Dim (Fin k)+1 = 4*k+3 ∧
    Fintype.card (Families k n)*(x.T+x.c) ≤ populationBound (k+n+1) ∧
    (betaQ (Dim (Fin k)) (count k n) x.T x.c x.K : ℝ) =
      cutpoint (Dim (Fin k)) (count k n) x.T x.c x.K := by
  dsimp only
  rw [emit_eq]
  obtain ⟨a,b,c,d,_⟩ := bounded_reduction g k
  exact ⟨a,b,c,d,beta_correct ..⟩

-- Remove the inductive polynomial grammar from the final resource estimate.
theorem power_majorant {p : ℕ → ℕ} (hp : Poly p) :
    ∃ c d : ℕ, ∀ x, p x ≤ c*(x+1)^d := by
  induction hp with
  | const c => exact ⟨c,0,by simp⟩
  | arg => exact ⟨1,1,by simp⟩
  | add _ _ ia ib =>
    obtain ⟨a,i,ha⟩ := ia
    obtain ⟨b,j,hb⟩ := ib
    refine ⟨a+b,i+j,fun x => ?_⟩
    rw [add_mul]
    exact Nat.add_le_add ((ha x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (by omega)))) ((hb x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega))))
  | mul _ _ ia ib =>
    obtain ⟨a,i,ha⟩ := ia
    obtain ⟨b,j,hb⟩ := ib
    refine ⟨a*b,i+j,fun x => ?_⟩
    rw [pow_add,mul_mul_mul_comm a b]
    exact Nat.mul_le_mul (ha x) (hb x)
  | pow m _ ih =>
    obtain ⟨a,i,ha⟩ := ih
    refine ⟨a^m,i*m,fun x => ?_⟩
    rw [pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (ha x) m

theorem resources :
    ∃ c d : ℕ, ∀ n k (g : Graph n),
    let x := emit (copies g k)
    Fintype.card (Families k n)*(x.T+x.c) +
      (Fintype.card (Link k n)+1)*Dim (Fin k)*Fintype.card (Families k n) ≤
      c*(k+n+1+1)^d := by
  obtain ⟨c,d,h⟩ := power_majorant (Poly.add polynomial_size entries_poly)
  refine ⟨c,d,fun n k g => ?_⟩
  dsimp only
  rw [emit_eq]
  exact (Nat.add_le_add (population_size _) (table_size k n)).trans (h _)
#print axioms rational_reduction
#print axioms resources
