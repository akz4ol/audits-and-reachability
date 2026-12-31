import Layout
namespace Audit
noncomputable section
open Finset
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
def chosen (s : ℝ) (ys : List ℝ) (m : Mask I E ys) (u : ℝ) :=
  vec u (fun i => selectedProj 1 0 s s (bits m i) ys)
        (fun i => selectedProj 0 1 s s (bits m i) ys)
def labelVec (z : I → ℝ × Bool) :=
  vec 1 (fun i => signedProj 1 0 (z i)) (fun i => signedProj 0 1 (z i))
def used {ys : List ℝ} (m : Mask I E ys) := univ.filter fun h => m h

lemma represented (s : ℝ) (ys : List ℝ) (G : Finset E) (w : E → Fin (Dim I) → ℝ) (τ : ℝ)
    (m : Mask I E ys) (xs : List (Token I E ys)) (nd : xs.Nodup) (eq : xs.toFinset = used m) :
    realValue (matrix s ys G w τ) xs = sq (fun j =>
      chosen s ys m (if m (.inl ()) then 1 else 0) j + τ*total (extras m G) w j) := by
  unfold realValue sq
  apply sum_congr rfl
  intro j _
  rw [← List.sum_toFinset _ nd,eq,used,sum_filter,mask_sum]
  rfl

lemma vertex_subset (s : ℝ) (ys : List ℝ) (G : Finset E) (w : E → Fin (Dim I) → ℝ) (τ : ℝ)
    (z : I → ℝ × Bool) (hz : ∀ i, (z i).1 ∈ s::ys) (J : Finset E) (sub : J ⊆ G) :
    ∃ xs : List (Token I E ys), xs.Nodup ∧
      sq (fun i => labelVec z i + τ*total J w i) ≤ realValue (matrix s ys G w τ) xs := by
  choose u hu using fun i => attain_label s ys (z i) (hz i)
  let m : Mask I E ys := fun h => match h with
    | .inl _ => true
    | .inr (.inl (i,j,b)) => if b then (u i j).1 else (u i j).2
    | .inr (.inr e) => decide (e ∈ J)
  have ex : extras m G = J := by ext e; simp [extras,m]; exact fun a => sub a
  have bit (i : I) (a b : ℝ) : selectedProj a b s s (bits m i) ys = signedProj a b (z i) := by
    rw [← hu]
    apply selected_agree
    intro j hj
    simp [bits,m,hj]
  have v : chosen s ys m 1 = labelVec z := by simp [chosen,labelVec,bit]
  refine ⟨(used m).toList,Finset.nodup_toList _,?_⟩
  rw [represented s ys G w τ m _ (Finset.nodup_toList _) (by simp),ex,if_pos (by rfl),v]

omit [Fintype E] [DecidableEq E] [DecidableEq I] in
lemma repair (x y : I → ℝ) (f : Fin (Dim I) → ℝ) (h : -(1/2) ≤ anc f) (b : Bool) :
    sq (fun j => vec (if b then 1 else 0) x y j + f j) ≤ sq (fun j => vec 1 x y j + f j) := by
  cases b
  · unfold sq
    rw [← Equiv.sum_comp (Fintype.equivFin (Ax I)),← Equiv.sum_comp (Fintype.equivFin (Ax I))
      (fun j => (vec 1 x y j + f j)^2),Fintype.sum_sum_type,Fintype.sum_sum_type]
    unfold anc at h
    simp [vec,Fintype.sum_sum_type]
    nlinarith
  · exact le_rfl

omit [Fintype E] [DecidableEq E] [DecidableEq I] in
lemma shift (v f : Fin (Dim I) → ℝ) (x y : I → ℝ) :
    dot v (fun j => vec 1 x y j + f j) =
    (anc v + dot v f) + ∑ i, (fstV v i*x i+sndV v i*y i) := by
  have h : dot v (fun j => vec 1 x y j + f j) = dot v (vec 1 x y) + dot v f := by
    simp [dot,mul_add,sum_add_distrib]
  rw [h,dot_vec]; ring
lemma signed_lin (a b : ℝ) (z : ℝ × Bool) :
    a*signedProj 1 0 z + b*signedProj 0 1 z = signedProj a b z := by
  unfold signedProj
  split <;> simp [proj]; ring

lemma realize (s : ℝ) (ys : List ℝ) (G : Finset E) (w : E → Fin (Dim I) → ℝ) (τ : ℝ)
    (down : ∀ J ⊆ G, -(1/2) ≤ anc (fun j => τ*total J w j))
    (xs : List (Token I E ys)) (nd : xs.Nodup) :
    ∃ J, J ⊆ G ∧ ∃ repaired : Fin (Dim I) → ℝ, realValue (matrix s ys G w τ) xs ≤ sq repaired ∧
    ∃ u : I → ℕ → Bool × Bool, ∀ dir : Fin (Dim I) → ℝ, ∃ (a b : I → ℝ) (c : ℝ),
      dot dir repaired = c + ∑ i, selectedProj (a i) (b i) s s (u i) ys ∧
      ∀ t : I → ℝ × Bool, (∀ i, (t i).1 ∈ s::ys) →
        dot dir (fun i => labelVec t i + τ*total J w i) =
          c + ∑ i, signedProj (a i) (b i) (t i) := by
  let m : Mask I E ys := fun h => decide (h ∈ xs.toFinset)
  have eq : xs.toFinset = used m := by ext; simp [used,m]
  let J := extras m G
  have sub : J ⊆ G := filter_subset _ _
  let f (j) := τ*total J w j
  refine ⟨J,sub,fun j => chosen s ys m 1 j + f j,?_,bits m,?_⟩
  · rw [represented s ys G w τ m xs nd eq]
    exact repair _ _ _ (down J sub) _
  · intro dir
    refine ⟨fstV dir,sndV dir,anc dir + dot dir f,?_,?_⟩
    · unfold chosen
      rw [shift]
      simp_rw [selected_lin (fstV dir _) (sndV dir _)]
    · intro t _
      unfold labelVec
      rw [shift]
      simp_rw [signed_lin]
      rfl
#print axioms realize
#print axioms vertex_subset
