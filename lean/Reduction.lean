import Allocation
import Constants
import Separation
namespace Audit
noncomputable section
variable {H : Type} [DecidableEq H] {r m : ℕ}
def risk (T c : ℝ) (a : Fin r → H → ℤ) (b : H → ℝ) (xs : List H) :=
  ((∑ j, (draw T c (fun h => a j h) xs + draw T c (fun h => -(a j h:ℝ)) xs)) +
    1/T*draw T c b xs) / (2*r+1/T)

lemma rescale {T c : ℝ} (ht : 0 < T) (hc : 0 < c)
    (a : Fin r → H → ℤ) (b : H → ℝ) (xs : List H) (fit : (xs.length:ℝ) ≤ T+c) :
    score T c (fun j h => a j h) b (levels xs) =
    (2*r+1/T)*((T+c)/T)^xs.length*risk T c a b xs := by
  simp only [score,factor ht hc _ xs fit,risk]
  have z : 0 < 2*(r:ℝ)+1/T := by positivity
  rw [mul_comm (2*(r:ℝ)+1/T),mul_assoc,mul_div_cancel₀ _ z.ne']
  simp only [Finset.mul_sum,mul_add]
  ring

theorem reduction {P c T : ℝ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : 1 ≤ P)
    (hc : c = 1000*(r+1)*(m+1)^4*P^4) (ht : T = 2*m*c)
    (a : Fin r → H → ℤ) (b : H → ℝ) (hb : ∀ h, b h = ∑ j, (a j h : ℝ)^2)
    (ba : ∀ j h, |(a j h:ℝ)| + m ≤ P) (bb : ∀ h, |b h| + m ≤ P)
    (K : ℤ) (hk : 1 ≤ K) (xs : List H) (len : xs.length = m) :
    let Z := 2*(r:ℝ)+1/T
    let U := T^2*(Z*((T+c)/T)^m*risk T c a b xs - Z)
    (xs.Nodup ∧ K ≤ normInt a (levels xs) ↔ (K:ℝ)-1/2 ≤ U) ∧
      1/4 < |U - ((K:ℝ)-1/2)| := by
  obtain ⟨cp,tp,fit,small,acc,drop⟩ :=
    constants (by exact_mod_cast hm : (1:ℝ) ≤ m) (by exact_mod_cast hr : (1:ℝ) ≤ r) hp hc ht
  dsimp only
  have f : (xs.length:ℝ) ≤ T+c := by rw [len]; linarith
  rw [← len,← rescale tp cp a b xs f]
  let A := (m:ℝ)*(2*P/T)
  have level (z) (hz : z ∈ levels xs) : (z.2:ℝ) < m := by
    exact_mod_cast (show z.2 < m by rw [← len]; exact levels_lt xs z hz)
  have bound (u : H → ℝ) (hu : ∀ h, |u h|+m ≤ P) :
      mass (plan T c u (levels xs)) ≤ A := by
    unfold A
    conv_rhs => rw [← len,← levels_length xs]
    apply plan_mass tp cp
    intro z hz
    constructor <;> linarith [level z hz,hu z.1]
  have pos (j) := bound _ (ba j)
  have cor := bound b bb
  by_cases hn : xs.Nodup
  · have h := distinct_bound tp small a b _ ((zero_iff xs).mpr hn) hb pos cor
    have e := h.trans_lt acc
    rw [and_iff_right hn,integer_gap _ _ K e]
    refine ⟨Iff.rfl,?_⟩
    rw [abs_lt] at e
    rcases le_or_gt K (normInt a (levels xs)) with k|k
    · have k' : (K:ℝ) ≤ normInt a (levels xs) := by exact_mod_cast k
      apply lt_of_lt_of_le _ (le_abs_self _)
      linarith
    · have k' : (normInt a (levels xs):ℝ)+1 ≤ K := by exact_mod_cast (show normInt a (levels xs)+1 ≤ K by omega)
      apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith
  · have neg (j) := bound (fun h => -(a j h:ℝ)) (by simpa using ba j)
    have h := (repeat_bound tp cp small (fun j h => a j h) b (levels xs)
      (fun z hz => by linarith [level z hz]) (repeated xs hn) pos neg cor).trans_lt drop
    have lo := mul_neg_of_pos_of_neg (by positivity : 0 < T^2) (sub_neg.mpr h)
    have kk : (1:ℝ) ≤ K := by exact_mod_cast hk
    refine ⟨iff_of_false (fun t => hn t.1) (by linarith),?_⟩
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith
#print axioms reduction
