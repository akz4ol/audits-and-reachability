import Polygon
import GridSearch
namespace Audit
noncomputable section
-- Two independent selection bits for each pair of opposite half-edges.
def signedHalf (b : Bool × Bool) (x : ℝ) :=
  (if b.1 then x/2 else 0) - (if b.2 then x/2 else 0)
lemma half_le (b : Bool × Bool) (x : ℝ) : signedHalf b x ≤ |x|/2 := by
  rcases b with ⟨u,v⟩
  cases u <;> cases v <;> simp [signedHalf] <;> linarith [le_abs_self x,neg_le_abs x,abs_nonneg x]
def selectedProj (a b s x : ℝ) (bits : ℕ → Bool × Bool) : List ℝ → ℝ
  | [] => signedHalf (bits 0) (-proj a b s - proj a b x)
  | y::ys => signedHalf (bits (ys.length+1)) (proj a b y-proj a b x) +
      selectedProj a b s y bits ys
lemma selected_le (a b s x : ℝ) (bits : ℕ → Bool × Bool) (ys : List ℝ) :
    selectedProj a b s x bits ys ≤ variation a b s x ys / 2 := by
  induction ys generalizing x with
  | nil => exact half_le _ _
  | cons y ys ih =>
    rw [selectedProj,variation,add_div]
    exact add_le_add (half_le _ _) (ih y)
def signedProj (a b : ℝ) (t : ℝ × Bool) :=
  if t.2 then proj a b t.1 else -proj a b t.1
lemma best (a b s : ℝ) (ys : List ℝ) (order : (s::ys).Pairwise (· ≤ ·))
    (ok : ∀ y ∈ s::ys, arc y) (bits : ℕ → Bool × Bool) :
    ∃ t : ℝ × Bool, t.1 ∈ s::ys ∧ selectedProj a b s s bits ys ≤ signedProj a b t := by
  classical
  obtain ⟨x,hx,h⟩ := Finset.exists_max_image (s::ys).toFinset (fun y => |proj a b y|)
    ⟨s,by simp⟩
  have e := (selected_le a b s s bits ys).trans (polygon_support a b s _ ys order ok
    (fun y hy => h y (List.mem_toFinset.mpr hy)))
  by_cases p : 0 ≤ proj a b x
  · exact ⟨(x,true),List.mem_toFinset.mp hx,by simpa [signedProj,abs_of_nonneg p] using e⟩
  · exact ⟨(x,false),List.mem_toFinset.mp hx,by simpa [signedProj,abs_of_neg (not_le.mp p)] using e⟩

lemma plane_sum {I Z : Type} [Fintype I] (s : ℝ) (ys : List ℝ)
    (order : (s::ys).Pairwise (· ≤ ·)) (ok : ∀ y ∈ s::ys, arc y)
    (a b : I → ℝ) (bits : I → ℕ → Bool × Bool) (shift : ℝ) (f : Z → ℝ)
    (assemble : ∀ t : I → ℝ × Bool, (∀ i, (t i).1 ∈ s::ys) →
      ∃ z, f z = shift + ∑ i, signedProj (a i) (b i) (t i)) :
    ∃ z, shift + ∑ i, selectedProj (a i) (b i) s s (bits i) ys ≤ f z := by
  choose t mem le using fun i => best (a i) (b i) s ys order ok (bits i)
  obtain ⟨z,hz⟩ := assemble t mem
  refine ⟨z,?_⟩
  rw [hz]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => le i)
#print axioms plane_sum
