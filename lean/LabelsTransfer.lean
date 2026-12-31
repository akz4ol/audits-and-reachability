import Asymptotic
import Union
namespace SpaceBound
open Classical Finset MeasureTheory Real
noncomputable section
variable {n k b t p d l B : ℕ}
abbrev LabelEdges (n d : ℕ) := Fin d → Fin n → Fin n → Prop
abbrev Broken (n : ℕ) := Finset (Fin n × Fin n)
def simpleNested (G : LabelEdges n d) :=
  (∀ j a, ¬ G j a a) ∧ ∀ i j, i ≤ j → ∀ a c, G j a c → G i a c
def labelAnswer (G : LabelEdges n d) (s v : Fin n) (j : Fin d) (F : Broken n) :=
  Oracle.Reach (fun a c => G j a c ∧ (a,c) ∉ F) s v

lemma allocate (S : Finset (V b t)) (hn : 1 ≤ n) (h : S.card ≤ n) :
    ∃ f : V b t → Fin n, ∀ a ∈ S, ∀ c ∈ S, f a = f c → a = c := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin n) by simpa using h)
  refine ⟨fun a => if ha : a ∈ S then g ⟨a,ha⟩ else ⟨0,hn⟩,?_⟩
  intro a ha c hc e
  simp only [dif_pos ha,dif_pos hc] at e
  exact congrArg Subtype.val (g.injective e)

def translate (S : Finset (V b t)) (f : V b t → Fin n) (F : Failure b t) : Broken n :=
  (F.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).image fun e => (f e.1,f e.2)

def liftLayer (k p : ℕ) (E : Exits b t) (f : V b t → Fin n) (a c : Fin n) :=
  ∃ u v, Edge k p E u v ∧ f u = a ∧ f v = c

lemma noLoop {E : Exits b t} {a c} (e : Edge k p E a c) : a ≠ c := by
  cases e with
  | descend => simp
  | step v i _ => cases i <;> simp [place]
  | finish v i j _ => cases i <;> simp [place]

lemma transport (size : b = 2^k) (E : Exits b t) (ok : ∀ u i v, E u i v → i ≤ p)
    (f : V b t → Fin n)
    (inj : ∀ a ∈ population b t k p, ∀ c ∈ population b t k p, f a = f c → a = c)
    (F : Failure b t) (v : Fin t) :
    Oracle.Reach (fun a c => liftLayer k p E f a c ∧ (a,c) ∉ translate (population b t k p) f F)
      (f (.branch 0 0)) (f (.sink v)) ↔ Reach k p E F (.sink v) := by
  let S := population b t k p
  have root : V.branch 0 0 ∈ S :=
    mem_union_left _ (mem_union_left _ (branch_mem (Nat.zero_le _) (by simp)))
  have sink : V.sink v ∈ S := mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
  have live : ∀ a c, Edge k p E a c →
      ((f a,f c) ∈ translate S f F ↔ (a,c) ∈ F) := by
    intro a c e
    obtain ⟨ha,hc⟩ := endpoints size E ok e
    constructor
    · intro h
      obtain ⟨⟨u,w⟩,huw,he⟩ := mem_image.mp h
      obtain ⟨hf,hu,hw⟩ := mem_filter.mp huw
      have h1 : u = a := inj _ hu _ ha (congrArg Prod.fst he)
      have h2 : w = c := inj _ hw _ hc (congrArg Prod.snd he)
      subst u; subst w; exact hf
    · intro h
      exact mem_image.mpr ⟨(a,c),mem_filter.mpr ⟨h,ha,hc⟩,rfl⟩
  constructor
  · have back : ∀ z, Oracle.Reach (fun a c => liftLayer k p E f a c ∧ (a,c) ∉ translate S f F)
        (f (.branch 0 0)) z → ∀ a ∈ S, f a = z → Reach k p E F a := by
      intro z h
      induction h with
      | root =>
        intro a ha eq
        rw [inj _ ha _ root eq]
        exact .start
      | step _ g ih =>
        obtain ⟨⟨u,w,e,eu,ew⟩,hf⟩ := g
        obtain ⟨hu,hw⟩ := endpoints size E ok e
        intro a ha eq
        rw [inj _ ha _ hw (eq.trans ew.symm)]
        apply Reach.next (ih _ hu eu) e
        intro bad
        exact hf (by rw [← eu,← ew]; exact (live _ _ e).mpr bad)
    exact fun h => back _ h _ sink rfl
  · intro h
    generalize hv : V.sink v = z at h ⊢
    clear hv
    induction h with
    | start => exact .root
    | next _ e hf ih => exact .step ih ⟨⟨_,_,e,rfl,rfl⟩,fun bad => hf ((live _ _ e).mp bad)⟩
#print axioms transport

theorem labelled_lower {δ ε : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (large : 6*log 2 ≤ δ*log n)
    (slack : (2:ℝ)^(k+1)*d ≤ (n:ℝ)^(1-δ)) (hp : 0 ≤ ε) (hu : ε < 1/2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : ∀ s : Fin n, ∃ (m : Ω → LabelEdges n d → Msg B)
        (read : Ω → Msg B → Fin n → Fin d → Broken n → Bool),
      ∀ G, simpleNested G → ∀ v j (F : Broken n), F.card ≤ k+1 →
      let bad := {w | (read w (m w G) v j F != decide (labelAnswer G s v j F)) = true}
      MeasurableSet bad ∧ μ.real bad ≤ ε) :
    rate ε * (δ/(8*log 2)) * n * (2^(k+1)*d) * log n ≤ (B : ℝ) := by
  apply asymptotic_lower hn hd large slack hp hu μ
  intro l t fit
  let S := population (2^k) t k (d*2^l)
  have sc : S.card ≤ n := by
    have hc := vertex_count (p := d*2^l) (t := t) (k := k) rfl
    exact (Nat.le_succ _).trans (hc.trans fit)
  obtain ⟨f,inj⟩ := allocate S hn sc
  obtain ⟨m,read,err⟩ := alg (f (.branch 0 0))
  let G : Family (2^k) t d l → LabelEdges n d :=
    fun x j => liftLayer k (d*2^l) (blocks x j) f
  refine ⟨fun w x => m w (G x),fun w z v j F => read w z (f (.sink v)) j (translate S f F),?_⟩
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
  have h := err (G x) hg (f (.sink v)) j (translate S f F) hf
  have eq : labelAnswer (G x) (f (.branch 0 0)) (f (.sink v)) j (translate S f F) ↔
      Reach k (d*2^l) (blocks x j) F (.sink v) :=
    transport rfl _ (block_fit le_rfl x j) f inj F v
  simpa only [eq] using h
#print axioms labelled_lower
