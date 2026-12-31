import Imports
namespace Audit

theorem sample_identity (n s x : ℕ) (hs : s ≤ n) (hx : x ≤ n) :
    ((n-s).choose x:ℝ) / n.choose x = ((n-x).choose s:ℝ) / n.choose s := by
  rw [div_eq_div_iff (by exact_mod_cast (Nat.choose_ne_zero hx))
                    (by exact_mod_cast (Nat.choose_ne_zero hs))]
  have h1 := Nat.choose_mul (n := n) (k := s+x) (s := s) (by omega)
  have h2 := Nat.choose_mul (n := n) (k := s+x) (s := x) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add] at h2
  exact_mod_cast (show (n-s).choose x * n.choose s = (n-x).choose s * n.choose x by
    rw [Nat.mul_comm, ← h1, Nat.mul_comm ((n-x).choose s), ← h2])

theorem normalize (T c l u : ℝ) (ht : 0 < T) (hc : 0 < c) (hl : l < T+c) :
    (T+u-l)*(T+c)/((T+c-l)*T) =
    1+(u-(c/(T+c))*l)/(T*(1-l/(T+c))) := by
  have h : 0 < T+c := by linarith
  have h' : 0 < T+c-l := by linarith
  have h'' : 0 < 1-l/(T+c) := sub_pos.mpr ((div_lt_one h).mpr hl)
  field_simp
  ring

def mass (z : List ℝ) : ℝ := (z.map (fun x => |x|)).sum
def expand (z : List ℝ) : ℝ := (z.map (fun x => 1+x)).prod
noncomputable def quad (z : List ℝ) : ℝ := (z.sum^2 - (z.map (fun x => x^2)).sum) / 2

lemma mass_nn (z : List ℝ) : 0 ≤ mass z := by
  induction z with
  | nil => simp [mass]
  | cons a t ih =>
    change 0 ≤ |a| + mass t
    exact add_nonneg (abs_nonneg _) ih

lemma quad_cons (a : ℝ) (z : List ℝ) :
    quad (a::z) = quad z + a*z.sum := by
  simp only [quad, List.sum_cons, List.map_cons]
  ring

theorem tails (z : List ℝ) (hm : mass z ≤ 1/2) :
    |expand z - 1| ≤ 2*mass z ∧
    |expand z - 1 - z.sum| ≤ 2*mass z^2 ∧
    |expand z - 1 - z.sum - quad z| ≤ 2*mass z^3 := by
  induction z with
  | nil => norm_num [mass, expand, quad]
  | cons a t ih =>
    have em : mass (a::t) = |a| + mass t := by simp [mass]
    have ep : expand (a::t) = (1+a)*expand t := by simp [expand]
    rw [em] at hm
    obtain ⟨h0,h1,h2⟩ := ih (by linarith [abs_nonneg a])
    have he : |expand t| ≤ 2 := by
      have hh := abs_add_le (expand t-1) 1
      rw [sub_add_cancel, abs_one] at hh
      linarith [abs_nonneg a]
    rw [em, ep, List.sum_cons, quad_cons]
    refine ⟨?_,?_,?_⟩
    · rw [show (1+a)*expand t-1 = (expand t-1) + a*expand t by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left he (abs_nonneg a)]
    · rw [show (1+a)*expand t-1-(a+t.sum) =
          (expand t-1-t.sum) + a*(expand t-1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg a),
        mul_nonneg (abs_nonneg a) (mass_nn t),sq_nonneg |a|]
    · rw [show (1+a)*expand t-1-(a+t.sum)-(quad t+a*t.sum) =
          (expand t-1-t.sum-quad t) + a*(expand t-1-t.sum) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg a),
        mul_nonneg (abs_nonneg a) (sq_nonneg (mass t)),
        mul_nonneg (sq_nonneg |a|) (mass_nn t), pow_nonneg (abs_nonneg a) 3]

theorem integer_gap (u : ℝ) (a K : ℤ) (err : |u - (a:ℝ)| < 1/4) :
    ((K:ℝ) - 1/2 ≤ u ↔ K ≤ a) := by
  rw [abs_lt] at err
  constructor
  · intro h
    by_contra! he
    have : (a:ℝ)+1 ≤ K := by exact_mod_cast (show a+1 ≤ K by omega)
    linarith
  · intro h
    have : (K:ℝ) ≤ a := by exact_mod_cast h
    linarith
end Audit
#print axioms Audit.sample_identity
#print axioms Audit.normalize
#print axioms Audit.tails
#print axioms Audit.integer_gap
