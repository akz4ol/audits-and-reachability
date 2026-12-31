import LabelsTransfer
import Mathlib.Logic.Equiv.Basic
namespace SpaceBound
open Classical Real MeasureTheory Finset
noncomputable section
variable {n k d B : ℕ}

abbrev Expiry (n d : ℕ) := Fin n → Fin n → Fin (d+1)
def layers (W : Expiry n d) : LabelEdges n d := fun j a c => j.val < (W a c).val
def expires (G : LabelEdges n d) : Expiry n d := fun a c =>
  ⟨weight (fun j (_ : Unit) => G j a c) (),by
    apply Nat.lt_succ_of_le
    exact Finset.sup_le fun j _ => j.isLt⟩

lemma expires_spec {G : LabelEdges n d} (h : simpleNested G) :
    (∀ a, (expires G a a).val = 0) ∧ layers (expires G) = G := by
  constructor
  · intro a
    simp [expires,weight,h.1]
  · funext j a c
    exact propext (snapshot (fun i (_ : Unit) => G i a c)
      (fun i r le _ => h.2 i r le a c) j ())

theorem fixed_source {δ ε : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (large : 6*log 2 ≤ δ*log n)
    (slack : (2:ℝ)^(k+1)*d ≤ (n:ℝ)^(1-δ)) (hp : 0 ≤ ε) (hu : ε < 1/2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source : Fin n)
    (alg : ∃ (m : Ω → Expiry n d → Msg B)
        (read : Ω → Msg B → Fin n → Fin d → Broken n → Bool),
      ∀ W, (∀ a, (W a a).val = 0) → ∀ v j (F : Broken n), F.card ≤ k+1 →
      let bad := {w | (read w (m w W) v j F != decide (labelAnswer (layers W) source v j F)) = true}
      MeasurableSet bad ∧ μ.real bad ≤ ε) :
    rate ε * (δ/(8*log 2)) * n * (2^(k+1)*d) * log n ≤ (B : ℝ) := by
  apply asymptotic_lower hn hd large slack hp hu μ
  intro l t fit
  let S := population (2^k) t k (d*2^l)
  have sc : S.card ≤ n := by
    have hc := vertex_count (p := d*2^l) (t := t) (k := k) rfl
    exact (Nat.le_succ _).trans (hc.trans fit)
  obtain ⟨g,gi⟩ := allocate S hn sc
  let e := Equiv.swap (g (.branch 0 0)) source
  let f := fun v => e (g v)
  have inj : ∀ a ∈ S, ∀ c ∈ S, f a = f c → a = c :=
    fun a ha c hc h => gi a ha c hc (e.injective h)
  have fs : f (.branch 0 0) = source := Equiv.swap_apply_left _ _
  obtain ⟨m,read,err⟩ := alg
  let G : Family (2^k) t d l → LabelEdges n d :=
    fun x j => liftLayer k (d*2^l) (blocks x j) f
  refine ⟨fun w x => m w (expires (G x)),fun w z v j F => read w z (f (.sink v)) j (translate S f F),?_⟩
  intro x v j F hF
  have hg : simpleNested (G x) := by
    constructor
    · rintro i a ⟨u,w,e,eu,ew⟩
      obtain ⟨hu',hw⟩ := endpoints rfl _ (block_fit le_rfl x i) e
      exact noLoop e (inj _ hu' _ hw (eu.trans ew.symm))
    · rintro i j' ij a c ⟨u,w,e,eu,ew⟩
      refine ⟨u,w,edge_mono ?_ e,eu,ew⟩
      rintro z h y ⟨r,hr,eq⟩
      exact ⟨r,ij.trans hr,eq⟩
  have hf : (translate S f F).card ≤ k+1 :=
    card_image_le.trans ((card_filter_le _ _).trans hF)
  obtain ⟨diag,ident⟩ := expires_spec hg
  have h := err (expires (G x)) diag (f (.sink v)) j (translate S f F) hf
  have eq : labelAnswer (G x) (f (.branch 0 0)) (f (.sink v)) j (translate S f F) ↔
      Reach k (d*2^l) (blocks x j) F (.sink v) :=
    transport rfl _ (block_fit le_rfl x j) f inj F v
  rw [ident,← fs] at h
  simpa only [eq] using h
#print axioms fixed_source
