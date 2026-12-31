import HalfEdges
namespace Audit
open Finset
noncomputable section
abbrev Ax (I : Type) := Unit ⊕ I ⊕ I
abbrev Dim (I : Type) [Fintype I] := Fintype.card (Ax I)
variable {I E : Type} [Fintype I]
def vec (u : ℝ) (x y : I → ℝ) : Fin (Dim I) → ℝ :=
  fun j => Sum.elim (fun _ => u) (Sum.elim x y) ((Fintype.equivFin (Ax I)).symm j)
def anc (v : Fin (Dim I) → ℝ) := v (Fintype.equivFin (Ax I) (.inl ()))
def fstV (v : Fin (Dim I) → ℝ) (i : I) := v (Fintype.equivFin (Ax I) (.inr (.inl i)))
def sndV (v : Fin (Dim I) → ℝ) (i : I) := v (Fintype.equivFin (Ax I) (.inr (.inr i)))
@[simp] lemma vec_a (u : ℝ) (x y : I → ℝ) : anc (vec u x y) = u := by simp [anc,vec]
@[simp] lemma vec_x (u : ℝ) (x y : I → ℝ) : fstV (vec u x y) = x := by funext; simp [fstV,vec]
@[simp] lemma vec_y (u : ℝ) (x y : I → ℝ) : sndV (vec u x y) = y := by funext; simp [sndV,vec]
lemma dot_vec (v : Fin (Dim I) → ℝ) (u : ℝ) (x y : I → ℝ) :
    dot v (vec u x y) = anc v*u + ∑ i, (fstV v i*x i+sndV v i*y i) := by
  unfold dot
  rw [← Equiv.sum_comp (Fintype.equivFin (Ax I)),Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [vec,anc,fstV,sndV,sum_add_distrib]
lemma sq_vec (u : ℝ) (x y : I → ℝ) :
    sq (vec u x y) = u^2 + ∑ i, (x i^2+y i^2) := by
  simpa [sq,dot,pow_two] using dot_vec (vec u x y) u x y

abbrev Token (I E : Type) (ys : List ℝ) := Unit ⊕ (I × Fin (ys.length+1) × Bool) ⊕ E
variable [Fintype E] [DecidableEq E] [DecidableEq I]
def piece (s : ℝ) (ys : List ℝ) (i : I) (j : Fin (ys.length+1)) (b : Bool) :=
  vec 0 (fun c => if c = i then (if b then 1 else -1)*edgeVal 1 0 s s ys j/2 else 0)
    (fun c => if c = i then (if b then 1 else -1)*edgeVal 0 1 s s ys j/2 else 0)

def matrix (s : ℝ) (ys : List ℝ) (G : Finset E) (w : E → Fin (Dim I) → ℝ) (τ : ℝ)
    (j : Fin (Dim I)) : Token I E ys → ℝ
  | .inl _ => vec (I := I) 1 0 0 j
  | .inr (.inl (i,n,b)) => piece s ys i n b j
  | .inr (.inr e) => if e ∈ G then τ*w e j else 0

abbrev Mask (I E : Type) (ys : List ℝ) := Token I E ys → Bool
def bits {ys : List ℝ} (m : Mask I E ys) (i : I) (n : ℕ) : Bool × Bool :=
  if h : n < ys.length+1 then
    (m (.inr (.inl (i,⟨n,h⟩,true))),m (.inr (.inl (i,⟨n,h⟩,false)))) else (false,false)

omit [Fintype E] [DecidableEq E] in
lemma piece_sum (s : ℝ) (ys : List ℝ) (m : Mask I E ys) (a b : ℝ) (c : I) :
    (∑ z : I × Fin (ys.length+1) × Bool, if m (.inr (.inl z)) then
      (if c = z.1 then (if z.2.2 then (1:ℝ) else -1)*edgeVal a b s s ys z.2.1/2 else 0) else 0)
      = selectedProj a b s s (bits m c) ys := by
  rw [Fintype.sum_prod_type,sum_eq_single c]
  · rw [← selected_sum,← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp [bits,signedHalf,show j.val ≤ ys.length by omega]
    split <;> split <;> ring
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

def extras {ys : List ℝ} (m : Mask I E ys) (G : Finset E) :=
  G.filter fun e => m (.inr (.inr e))

lemma mask_sum (s : ℝ) (ys : List ℝ) (G : Finset E) (w : E → Fin (Dim I) → ℝ) (τ : ℝ)
    (m : Mask I E ys) (j : Fin (Dim I)) :
    (∑ h, if m h then matrix s ys G w τ j h else 0) =
      vec (if m (.inl ()) then 1 else 0)
        (fun i => selectedProj 1 0 s s (bits m i) ys)
        (fun i => selectedProj 0 1 s s (bits m i) ys) j +
      τ*total (extras m G) w j := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have ex : (∑ e, if m (.inr (.inr e)) then matrix s ys G w τ j (.inr (.inr e)) else 0)
      = τ*total (extras m G) w j := by
    unfold total extras
    rw [mul_sum,sum_filter]
    conv_rhs => rw [show G = univ.filter (fun e => e ∈ G) by ext; simp, sum_filter]
    apply sum_congr rfl
    intro e _
    simp only [matrix]
    split_ifs <;> simp_all
  rw [ex,← add_assoc]
  congr 1
  simp only [matrix,piece,vec]
  cases (Fintype.equivFin (Ax I)).symm j with
  | inl u => cases h : m (.inl ()) <;> simp [h]
  | inr z =>
    cases z with
    | inl i => simpa using piece_sum s ys m 1 0 i
    | inr i => simpa using piece_sum s ys m 0 1 i
