import Rational
namespace Audit.Code
variable {n k : ℕ}
def thresholdInt (n k e r m pairs : ℕ) : ℤ :=
  let D := Dnat n e r m
  let τ := scale n e
  let Y := (k:ℚ)+1+2*τ*gap n*pairs
  let U := (k:ℚ)+1+2*τ*gap n*((pairs:ℚ)-1)+τ*gap n/10
  ⌈(D:ℚ)^2*(Y+U)/2⌉
def betaQ (r m T c : ℕ) (K : ℤ) : ℚ :=
  let Z := 2*(r:ℚ)+1/T
  (Z+((K:ℚ)-1/2)/(T:ℚ)^2)/(Z*(((T:ℚ)+c)/T)^m)
lemma beta_correct (r m T c : ℕ) (K : ℤ) :
    (betaQ r m T c K : ℝ) = cutpoint r m T c K := by
  simp [betaQ,cutpoint]
lemma threshold_correct (A : Input k n) :
    thresholdInt n k (links A).card (Dim (Fin k)) (count k n) (Fintype.card (Pair k)) =
      (output A).K := by
  simp only [thresholdInt,output,construct,high,low,tau]
  rw [← cast_ceil]
  simp [cast_scale,cast_gap]
def enabled (A : Input k n) : Items k n → Bool
  | .inr (.inr l) => A l.1 l.2.1.1 l.2.2.1 && l.2.1.2 && l.2.2.2
  | _ => true

def entry (A : Input k n) (e r m : ℕ) (a : Ax (Fin k)) (h : Items k n) :=
  if enabled A h then tableEntry n e r m a h else 0

theorem entry_correct (A : Input k n) (a : Ax (Fin k)) (h : Items k n) :
    entry A (links A).card (Dim (Fin k)) (count k n) a h =
    (output A).a (idx a) (.inl h) := by
  rw [local_table,entry,table_correct]
  have h1 : enabled A h = selectBit A (.inl h) := by
    rcases h with i|j|l
    · rfl
    · rfl
    · simp [enabled,selectBit,links,Bool.and_assoc]
  rw [h1]
#print axioms threshold_correct
#print axioms entry_correct
#print axioms beta_correct
