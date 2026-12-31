import Sorted
import Mathlib.Analysis.Real.Sqrt
namespace Audit
open Finset
noncomputable section
variable {H : Type} [Fintype H] [DecidableEq H] {q : ℕ}
def units (N : H → ℕ) : Finset (H × ℕ) :=
  univ.biUnion fun h => (range (N h)).image fun l => (h,l)
@[simp] theorem mem_units (N : H → ℕ) (z : H × ℕ) : z ∈ units N ↔ z.2 < N z.1 := by
  rcases z with ⟨h,l⟩
  simp [units]

def allocation (S : Finset (H × ℕ)) (h : H) := (S.filter fun z => z.1 = h).card

omit [Fintype H] in
theorem fiber (S : Finset (H × ℕ)) (hi : initial S) (h : H) :
    S.filter (fun z => z.1 = h) = (range (allocation S h)).image (fun l => (h,l)) := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    apply mem_filter.mpr
    refine ⟨?_,rfl⟩
    by_contra hn
    have sub : S.filter (fun z => z.1 = h) ⊆ (range l).image (fun j => (h,j)) := by
      rintro ⟨u,j⟩ hp
      obtain ⟨p,e⟩ := mem_filter.mp hp
      change u = h at e
      subst u
      refine mem_image.mpr ⟨j,mem_range.mpr ?_,rfl⟩
      by_contra! le
      rcases le.eq_or_lt with e|lt
      · subst j; exact hn p
      exact hn (hi _ _ _ lt p)
    exact (mem_range.mp hl).not_ge ((card_le_card sub).trans (card_image_le.trans (card_range _).le))
  · rw [card_image_of_injective _ (by intro i j eq; exact congrArg Prod.snd eq),card_range]
    exact le_rfl

set_option maxHeartbeats 2000000 in
theorem prefix_model (N : H → ℕ) (S : Finset (H × ℕ)) (hi : initial S)
    (sub : S ⊆ units N) :
    (∑ h, allocation S h) = S.card ∧ (∀ h, allocation S h ≤ N h) ∧
    ∀ s : H → ℕ, (∏ z ∈ S, ratio (N z.1) (s z.1) z.2) =
      ∏ h, ((N h-s h).choose (allocation S h):ℝ)/(N h).choose (allocation S h) := by
  have fit (h : H) : allocation S h ≤ N h := by
    by_contra! lt
    have a : (h,N h) ∈ S.filter (fun z => z.1 = h) := by
      rw [fiber S hi h]; exact mem_image.mpr ⟨_,mem_range.mpr lt,rfl⟩
    exact (lt_irrefl (N h)) ((mem_units _ _).mp (sub (mem_filter.mp a).1))
  refine ⟨?_,fit,?_⟩
  · simpa [allocation] using (sum_fiberwise S Prod.fst (fun _ => (1:ℕ)))
  intro s
  rw [← prod_fiberwise S Prod.fst]
  apply prod_congr rfl
  intro h _
  rw [fiber S hi h,prod_image (by intro i _ j _ he; exact congrArg Prod.snd he)]
  exact choose_prefix (N h) (s h) (allocation S h) (fit h)

def rates (N : H → ℕ) (s : Fin q → H → ℕ) (i : Fin q) (z : H × ℕ) :=
  ratio (N z.1) (s i z.1) z.2

def plans (N : H → ℕ) (s : Fin q → H → ℕ) (k : ℕ) (w : Fin q → ℕ) :=
  takeTop (marginal (rates N s) w) (units N) k

theorem concrete_grid [NeZero q] (N : H → ℕ) (s : Fin q → H → ℕ)
    (p : Fin q → ℝ) (pn : ∀ i, 0 ≤ p i) (S : Finset (H × ℕ)) (hs : S ⊆ units N)
    (J : ℕ) (jp : 0 < J) :
    let V := ∑ i, values p (rates N s) S i
    0 < V →
    ∃ w : Fin q → ℕ, (∀ i, w i ≤ J) ∧ (∃ i, w i = J) ∧
      let T := plans N s S.card w
      T ⊆ units N ∧ initial T ∧ T.card = S.card ∧
      (1-4*(q:ℝ)/(J:ℝ)^2)*V ≤ ∑ i, values p (rates N s) T i := by
  intro V vp
  let v := rates N s
  have vn : ∀ i a, 0 ≤ v i a := by intros; unfold v rates ratio; positivity
  let a i := Real.sqrt (values p v S i / V)
  have ref (i) : values (fun i => p i/V) v S i = a i ^ 2 := by
    unfold a
    rw [Real.sq_sqrt (show 0 ≤ values p v S i / V from div_nonneg (mul_nonneg (pn i) (prod_nonneg fun j _ => vn i j)) vp.le)]
    unfold values; ring
  have total (T : Finset (H × ℕ)) :
      (∑ i, values (fun i => p i/V) v T i) = (∑ i, values p v T i)/V := by
    rw [div_eq_mul_inv,Finset.sum_mul]; apply sum_congr rfl; intros; unfold values; ring
  have norm : ∑ i, a i ^ 2 = 1 := by
    simp_rw [← ref]
    rw [total]
    exact div_self vp.ne'
  have sp (w : Fin q → ℕ) := take_spec (marginal v w) (units N) S.card (card_le_card hs)
  obtain ⟨w,hw,eq,bd⟩ := greedy_grid J jp (fun i => p i/V) v S
    (fun i => div_nonneg (pn i) vp.le) vn a (fun _ => Real.sqrt_nonneg _) norm ref
    (plans N s S.card) (fun w => (sp w).2.1)
    (fun w i hi j hj hn _ => ((sp w).2.2 j hj i (hs hi) hn).1)
  rw [total] at bd
  refine ⟨w,hw,eq,(sp w).1,?_,(sp w).2.1,(le_div_iff₀ vp).mp bd⟩
  apply sorted_prefix N _ _ (card_le_card hs) (mem_units N)
  intro h i j le lt
  exact prod_le_prod (fun z _ => pow_nonneg (vn z _) _)
    (fun z _ => pow_le_pow_left₀ (vn z _) (decreasing le lt) _)
#print axioms prefix_model
#print axioms concrete_grid
