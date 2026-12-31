import Valid
import Recourse
namespace Audit
variable {m r : ℕ}
lemma factor_cap (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hm : (m:ℝ)*x ≤ 1/2) :
    (1+x)^m ≤ 2 := by
  have key (i : ℕ) : (1-(i:ℝ)*x)*(1+x)^i ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',← mul_assoc]
      push_cast
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg x)]
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ (1+x)^m by positivity)
  linarith [key m]

theorem probability_gap {H : Type} [DecidableEq H] {P c T : ℝ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : 1 ≤ P)
    (hc : c = 1000*(r+1)*(m+1)^4*P^4) (ht : T = 2*m*c)
    (a : Fin r → H → ℤ) (b : H → ℝ) (hb : ∀ h, b h = ∑ j, (a j h : ℝ)^2)
    (ba : ∀ j h, |(a j h:ℝ)| + m ≤ P) (bb : ∀ h, |b h| + m ≤ P)
    (K : ℤ) (hk : 1 ≤ K) (xs : List H) (len : xs.length = m) :
    1/(8*T^2*(2*r+1)) < |risk T c a b xs - cutpoint r m T c K| := by
  have mm : (1:ℝ) ≤ m := by exact_mod_cast hm
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨cp,tp,_,_,_,_⟩ := constants mm rr hp hc ht
  obtain ⟨_,ct,pc⟩ := enough rr mm hp hc ht
  have ht1 : 1 ≤ T := by linarith
  have z : 0 < 2*(r:ℝ)+1/T := by positivity
  have pow : ((T+c)/T)^m ≤ 2 := by
    rw [add_div,div_self tp.ne']
    exact factor_cap m _ (by positivity) (by rw [← mul_div_assoc]; apply (div_le_iff₀ tp).mpr; linarith)
  let D := (2*(r:ℝ)+1/T)*((T+c)/T)^m
  have dp : 0 < D := by unfold D; positivity
  have db : D ≤ (2*(r:ℝ)+1)*2 :=
    mul_le_mul (by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ht1])
      pow (by positivity) (by positivity)
  have eq : D*cutpoint r m T c K = 2*r+1/T+((K:ℝ)-1/2)/T^2 :=
    mul_div_cancel₀ _ dp.ne'
  have g := (reduction hm hr hp hc ht a b hb ba bb K hk xs len).2
  have e : T^2*D*(risk T c a b xs-cutpoint r m T c K) =
      T^2*(D*risk T c a b xs-(2*r+1/T))-((K:ℝ)-1/2) := by
    rw [mul_assoc,mul_sub D,eq]
    field_simp
    ring
  have bound : 1/4 < T^2*D*|risk T c a b xs-cutpoint r m T c K| := by
    rw [← abs_of_pos (show 0 < T^2*D by positivity),← abs_mul,e]
    exact g
  apply (div_lt_iff₀ (by positivity : 0 < 8*T^2*(2*(r:ℝ)+1))).mpr
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left db (sq_nonneg T))
    (abs_nonneg (risk T c a b xs-cutpoint r m T c K))]
#print axioms probability_gap
end Audit

namespace Threshold
open Vertex Finset
variable {b : ℕ}
def graphOf (S : Finset (Vertex b × Vertex b)) (x y : Vertex b) := (x,y) ∈ S

theorem linear_changes (C : ℕ) (hb : 1 ≤ b) (large : 8*C ≤ b)
    (S : ℕ → Finset (Vertex b × Vertex b))
    (cap : (S 0).card ≤ C*(3*b+1))
    (sub : ∀ (i : Fin b) x y, graphOf (S (i.val+1)) x y → Edge (i.val+1) x y)
    (ok : ∀ (i : Fin b) y, Path (live i (Edge (i.val+1))) y →
      Path (live i (graphOf (S (i.val+1)))) y) :
    (3*b+1)*b ≤ 8 * ∑ i ∈ range b, (S (i+1) \ S i).card := by
  let f : Fin b × Fin b → Vertex b × Vertex b := fun p => (hub p.1,sink p.2)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ e
    simpa [f] using e
  have compare (A T : Finset (Vertex b × Vertex b)) :
      (selected (graphOf A) \ selected (graphOf T)).card ≤ (A \ T).card := by
    classical
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro e he
    obtain ⟨p,h,rfl⟩ := mem_image.mp he
    obtain ⟨pa,pt⟩ := mem_sdiff.mp h
    unfold selected at pa pt
    apply mem_sdiff.mpr
    exact ⟨(mem_filter.mp pa).2,fun bad => pt (mem_filter.mpr ⟨mem_univ _,bad⟩)⟩
  have init : (selected (graphOf (S 0))).card ≤ C*(3*b+1) := by
    simpa [selected,graphOf] using (compare (S 0) ∅).trans (by simpa using cap)
  have h := sequence_bound (fun i => graphOf (S i)) sub ok _ init
  have e := sum_le_sum (s := range b) (fun i _ => compare (S (i+1)) (S i))
  have a := Nat.mul_le_mul large (show 3*b+1 ≤ 4*b by omega)
  nlinarith
#print axioms linear_changes
end Threshold
