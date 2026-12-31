import GraphSpace
namespace SpaceBound
open Finset V
variable {k b p t d l : ℕ}
def layer (b t i : ℕ) : Finset (V b t) := (range (2^i)).image (branch i)
def treeSet (b t : ℕ) : ℕ → Finset (V b t)
  | 0 => layer b t 0
  | k+1 => treeSet b t k ∪ layer b t (k+1)
lemma tree_size (b t k : ℕ) : (treeSet b t k).card+1 ≤ 2^(k+1) := by
  induction k with
  | zero => simp [treeSet,layer]
  | succ k ih =>
    rw [treeSet,pow_succ _ (k+1)]
    have h := card_union_le (treeSet b t k) (layer b t (k+1))
    have u : (layer b t (k+1)).card ≤ 2^(k+1) := card_image_le.trans (card_range _).le
    omega
lemma branch_mem {i y : ℕ} (hi : i ≤ k) (hy : y < 2^i) :
    branch i y ∈ treeSet b t k := by
  have h : branch i y ∈ layer b t i := mem_image.mpr ⟨y,mem_range.mpr hy,rfl⟩
  induction k with
  | zero => have : i = 0 := by omega
            subst i; exact h
  | succ k ih =>
    rw [treeSet,mem_union]
    rcases hi.eq_or_lt with e|e
    · subst i; exact .inr h
    · exact .inl (ih (by omega))

def population (b t k p : ℕ) : Finset (V b t) :=
  (treeSet b t k ∪ (((univ : Finset (Fin b)) ×ˢ range p).image fun z => chain z.1 z.2)) ∪
    (univ.image sink)

theorem vertex_count (size : b = 2^k) :
    (population b t k p).card+1 ≤ 2*b+b*p+t := by
  let C : Finset (V b t) := ((univ : Finset (Fin b)) ×ˢ range p).image fun z => chain z.1 z.2
  let S : Finset (V b t) := univ.image sink
  have hc : C.card ≤ b*p := card_image_le.trans (by simp)
  have hs : S.card ≤ t := card_image_le.trans (by simp)
  have a := tree_size b t k
  rw [pow_succ,← size] at a
  change (treeSet b t k ∪ C ∪ S).card+1 ≤ _
  have g := card_union_le (treeSet b t k) C
  have f := card_union_le (treeSet b t k ∪ C) S
  omega

lemma place_mem (size : b = 2^k) (u : Fin b) (i : ℕ) (hi : i ≤ p) :
    place k u i ∈ population b t k p := by
  apply mem_union_left
  cases i with
  | zero => exact mem_union_left _ (branch_mem le_rfl (by rw [← size]; exact u.isLt))
  | succ j => exact mem_union_right _ (mem_image.mpr ⟨(u,j),mem_product.mpr ⟨mem_univ _,mem_range.mpr hi⟩,rfl⟩)

theorem endpoints (size : b = 2^k) (E : Exits b t) (ok : ∀ u i v, E u i v → i ≤ p)
    {x y} (e : Edge k p E x y) : x ∈ population b t k p ∧ y ∈ population b t k p := by
  cases e with
  | descend i y lt hy =>
    rw [pow_succ,← Nat.div_lt_iff_lt_mul (by decide)] at hy
    exact ⟨mem_union_left _ (mem_union_left _ (branch_mem lt.le hy)),
      mem_union_left _ (mem_union_left _ (branch_mem lt (by rw [pow_succ,← Nat.div_lt_iff_lt_mul (by decide)]; exact hy)))⟩
  | step v i lt => exact ⟨place_mem size _ _ lt.le,place_mem size _ _ lt⟩
  | finish v i j h =>
    exact ⟨place_mem size _ _ (ok v i j h),mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩

lemma block_fit (fit : d * 2^l ≤ p) (x : Family b t d l) (j : Fin d) :
    ∀ u i v, blocks x j u i v → i ≤ p := by
  rintro u i v ⟨a,_,rfl⟩
  exact inside x _ fit
lemma optional_fit (x : Cells b t d → Bool) (j : Fin d) :
    ∀ u i v, choices x j u i v → i ≤ d-1 := by
  rintro u i v ⟨a,_,rfl,_⟩
  omega
#print axioms vertex_count
#print axioms endpoints
