import General
import Growth
open Real MeasureTheory
namespace SpaceBound
open Classical
theorem asymptotic_lower {n k d B : ℕ} {δ ε : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (large : 6*log 2 ≤ δ*log n)
    (slack : (2:ℝ)^(k+1)*d ≤ (n:ℝ)^(1-δ)) (hp : 0 ≤ ε) (hu : ε < 1/2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : ∀ l t : ℕ, 2*2^k+2^k*(d*2^l)+t ≤ n →
      ∃ (m : Ω → Family (2^k) t d l → Msg B)
        (read : Ω → Msg B → Fin t → Fin d → Failure (2^k) t → Bool),
      ∀ x v j (F : Failure (2^k) t), F.card ≤ k+1 →
      let bad := {s | (read s (m s x) v j F != decide (Reach k (d*2^l) (blocks x j) F (.sink v))) = true}
      MeasurableSet bad ∧ μ.real bad ≤ ε) :
    rate ε * (δ/(8*log 2)) * n * (2^(k+1)*d) * log n ≤ (B : ℝ) := by
  obtain ⟨l,t,fit,h⟩ := scale (b := 2^k) hn (by exact Nat.one_le_pow _ _ (by decide)) hd large (by
    push_cast; rw [pow_succ'] at slack; exact slack)
  obtain ⟨m,read,err⟩ := alg l t fit
  have b := position_tapes rfl le_rfl (by positivity) ε hp hu μ m read err
  apply le_trans _ b
  have e := mul_le_mul_of_nonneg_left h (rate_pos hp hu).le
  push_cast at e
  push_cast
  rw [pow_succ']
  linarith

-- A padded list with nR slots, including an unused-slot symbol.
abbrev Records (n d R : ℕ) := Fin (n*R) → Option (Fin n × Fin n × Fin d)
theorem upper_records {n d R : ℕ} (hn : 2 ≤ n) (hd : d ≤ n) :
    ∃ B : ℕ, Nonempty (Records n d R ↪ Msg B) ∧
      (B:ℝ) ≤ (7/log 2)*n*R*log n := by
  let u := Nat.log 2 n + 1
  have hu : n < 2^u := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨(1+3*u)*(n*R),?_,?_⟩
  · apply Function.Embedding.nonempty_of_card_le
    simp [Records,Msg,Fintype.card_option]
    rw [pow_mul 2,← Nat.mul_assoc n n d]
    apply Nat.pow_le_pow_left
    have h : n*n*d ≤ (2^u)^3 := by
      rw [pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hu.le hu.le) (hd.trans hu.le)
    rw [pow_add,pow_one,mul_comm 3,pow_mul]
    have : 0 < (2^u)^3 := by positivity
    omega
  · have lp : 0 < log 2 := log_pos (by norm_num)
    have h2 : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
    have a := log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 n)
      (show (2:ℝ)^Nat.log 2 n ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    rw [log_pow] at a
    unfold u
    push_cast
    have e : 1+3*((Nat.log 2 n:ℝ)+1) ≤ 7/log 2*log n := by field_simp; linarith
    linarith [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)*R)]
#print axioms asymptotic_lower
#print axioms upper_records
