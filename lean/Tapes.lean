import GraphSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Finset
namespace SpaceBound
open Classical
variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A]
theorem compress (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → A → Bool)
    (meas : ∀ a, MeasurableSet {s | e s a = true}) :
    ∃ (S : Finset (A → Bool)) (rep : S → Ω) (w : S → ℝ),
      (∀ t, 0 < w t) ∧ ∑ t, w t = 1 ∧
      ∀ a, ∑ t, w t * bit (e (rep t) a) = μ.real {s | e s a = true} := by
  let f (z : A → Bool) := {s | e s = z}
  have mf (z) : MeasurableSet (f z) := by
    have eq : f z = ⋂ a, {s | e s a = z a} := by ext s; simp [f,funext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro a
    cases z a
    · convert (meas a).compl using 1
      ext s; simp
    · exact meas a
  let W (z) := μ.real (f z)
  let S := univ.filter (fun z => 0 < W z)
  have wp (t : S) : 0 < W t.val := (mem_filter.mp t.property).2
  have pick (t : S) : ∃ s, e s = t.val := by
    by_contra! h
    have eq : f t.val = ∅ := by ext s; simp [f,h]
    have p := wp t
    simp [W,eq] at p
  choose rep hr using pick
  have total (g : (A → Bool) → ℝ) :
      ∑ t : S, W t.val * g t.val = ∑ z, W z * g z := by
    rw [← Finset.sum_subtype S (p := fun z => z ∈ S) (fun _ => Iff.rfl) (fun z => W z * g z)]
    apply sum_subset (subset_univ _)
    intro z _ hz
    have h : W z ≤ 0 := by simpa [S] using hz
    rw [le_antisymm h measureReal_nonneg,zero_mul]
  have hd (s : Finset (A → Bool)) : (↑s : Set _).PairwiseDisjoint f := by
    intro x _ y _ ne
    exact Set.disjoint_left.mpr fun _ hx hy => ne (Eq.trans (Eq.symm hx) hy)
  refine ⟨S,rep,fun t => W t.val,wp,?_,?_⟩
  · have a := total (fun _ => 1)
    simp only [mul_one] at a
    rw [a]
    have u : (⋃ z ∈ (univ : Finset (A → Bool)), f z) = Set.univ := by
      ext s; simp [f]
    unfold W
    rw [← measureReal_biUnion_finset (μ := μ) (hd univ) (fun z _ => mf z),u,probReal_univ]
  · intro a
    simp_rw [hr]
    rw [total (fun z => bit (z a))]
    let T := univ.filter fun z : A → Bool => z a = true
    have eq : {s | e s a = true} = ⋃ z ∈ T, f z := by
      ext s; simp [T,f]
    rw [eq,measureReal_biUnion_finset (hd T) (fun z _ => mf z)]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    cases z a <;> simp [bit,W]
