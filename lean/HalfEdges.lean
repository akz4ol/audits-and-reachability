import Certified
noncomputable section
namespace Audit
open Finset
-- Reversed slot numbers, closing edge in slot zero.
def edgeVal (a b s x : ℝ) : List ℝ → ℕ → ℝ
  | [],_ => -proj a b s - proj a b x
  | y::ys,i => if i = ys.length+1 then proj a b y - proj a b x else edgeVal a b s y ys i

lemma selected_sum (a b s x : ℝ) (bits : ℕ → Bool × Bool) (ys : List ℝ) :
    (∑ i ∈ range (ys.length+1), signedHalf (bits i) (edgeVal a b s x ys i)) =
    selectedProj a b s x bits ys := by
  induction ys generalizing x with
  | nil => simp [edgeVal,selectedProj]
  | cons y ys ih =>
    rw [List.length_cons,sum_range_succ,selectedProj,add_comm,← ih y]
    congr 1
    · simp [edgeVal]
    · apply sum_congr rfl
      intro i hi
      simp [edgeVal,(mem_range.mp hi).ne]

lemma selected_agree {bits u : ℕ → Bool × Bool} (a b s x : ℝ) (ys : List ℝ)
    (eq : ∀ i, i ≤ ys.length → bits i = u i) :
    selectedProj a b s x bits ys = selectedProj a b s x u ys := by
  rw [← selected_sum,← selected_sum]
  exact sum_congr rfl fun i hi => by rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma all_neg (a b s x : ℝ) (ys : List ℝ) :
    selectedProj a b s x (fun _ => (false,true)) ys = (proj a b x + proj a b s)/2 := by
  induction ys generalizing x with
  | nil => simp [selectedProj,signedHalf]; ring
  | cons y ys ih => rw [selectedProj,ih]; simp [signedHalf]; ring

lemma attain_pos (s x t : ℝ) (ys : List ℝ) (h : t ∈ x::ys) :
    ∃ bits : ℕ → Bool × Bool, ∀ a b, selectedProj a b s x bits ys =
      proj a b t + (proj a b s - proj a b x)/2 := by
  induction ys generalizing x with
  | nil =>
    simp at h; subst t
    exact ⟨fun _ => (false,true),fun a b => by rw [all_neg]; ring⟩
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨fun _ => (false,true),fun a b => by rw [all_neg]; ring⟩
    obtain ⟨bits,k⟩ := ih y h
    let f (i : ℕ) := if i = ys.length+1 then (true,false) else bits i
    refine ⟨f,fun a b => ?_⟩
    rw [selectedProj,selected_agree (bits := f) (u := bits) _ _ _ y ys
      (fun i hi => if_neg (by omega)),k]
    simp [f,signedHalf]
    ring

lemma attain_label (s : ℝ) (ys : List ℝ) (z : ℝ × Bool) (h : z.1 ∈ s::ys) :
    ∃ bits : ℕ → Bool × Bool, ∀ a b, selectedProj a b s s bits ys = signedProj a b z := by
  obtain ⟨u,hu⟩ := attain_pos s s z.1 ys h
  by_cases p : z.2 = true
  · exact ⟨u,fun a b => by simp [hu,signedProj,p]⟩
  refine ⟨fun i => (u i).swap,fun a b => ?_⟩
  have neg : selectedProj a b s s (fun i => (u i).swap) ys = -selectedProj a b s s u ys := by
    rw [← selected_sum,← selected_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp [signedHalf]
  rw [neg]
  simp [hu,signedProj,p]

lemma proj_lin (a b x : ℝ) : proj a b x = a*proj 1 0 x + b*proj 0 1 x := by simp [proj]
lemma edge_lin (a b s x : ℝ) (ys : List ℝ) (i : ℕ) :
    edgeVal a b s x ys i = a*edgeVal 1 0 s x ys i + b*edgeVal 0 1 s x ys i := by
  induction ys generalizing x with
  | nil => simp [edgeVal,proj]; ring
  | cons y ys ih =>
    simp only [edgeVal]
    split
    · simp [proj]; ring
    · exact ih y
lemma selected_lin (a b s : ℝ) (ys : List ℝ) (u : ℕ → Bool × Bool) :
    selectedProj a b s s u ys = a*selectedProj 1 0 s s u ys + b*selectedProj 0 1 s s u ys := by
  simp only [← selected_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [edge_lin a b]
  unfold signedHalf
  split <;> split <;> ring
#print axioms attain_label
