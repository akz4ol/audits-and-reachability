import Static
import FixedSource
namespace SpaceBound
open Finset Classical
theorem expiry_upper {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n) (k : ℕ) (s : Fin n) :
    ∃ (B : ℕ) (write : Expiry n d → Msg B)
      (read : Msg B → Fin n → Fin d → Broken n → Bool),
      (B:ℝ) ≤ (7/Real.log 2)*n*(↑(2^k*d : ℕ))*Real.log n ∧
      ∀ W v j F, F.card ≤ k →
        read (write W) v j F = decide (labelAnswer (layers W) s v j F) := by
  obtain ⟨B,decode,bound,alg⟩ := CutBound.full_decoder s hn hd k
  let edges (W : Expiry n d) (j : Fin d) : Broken n :=
    univ.filter (fun e => layers W j e.1 e.2)
  choose write hw using fun W => alg (edges W)
  refine ⟨B,write,fun m v j F => decide (paths (decode m j) F s v),bound,?_⟩
  intro W v j F hf
  apply decide_eq_decide.mpr
  simpa [labelAnswer,paths,edges] using hw W j F hf v
#print axioms expiry_upper
