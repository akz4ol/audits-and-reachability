import Tables
namespace Audit.Code
variable {n k : ℕ}
def coord (n j : ℕ) (axis : Bool) : ℚ :=
  let x := ((j:ℚ)+1)/(2*(n+1))
  if axis then (1-x^2)/(1+x^2) else 2*x/(1+x^2)
def sign (b : Bool) : ℚ := if b then 1 else -1
def edge (n : ℕ) (axis : Bool) (x : ℕ) : List ℕ → ℕ → ℚ
  | [],_ => -coord n 0 axis - coord n x axis
  | y::ys,i => if i = ys.length+1 then coord n y axis - coord n x axis
               else edge n axis y ys i
def gap (n : ℕ) : ℚ := 1/(8*((n:ℚ)+1)^2)
def scale (n e : ℕ) : ℚ := gap n/(100*((e:ℚ)+1)^2)
def plane (axis : Bool) (i : Fin k) (l : Link k n) :=
  (if i = l.1.val.1 then sign l.2.1.2 * coord n l.2.1.1 axis else 0) +
  (if i = l.1.val.2 then sign l.2.2.2 * coord n l.2.2.1 axis else 0)
def capQ (l : Link k n) : Ax (Fin k) → ℚ
  | .inl _ => gap n - 2
  | .inr (.inl i) => plane true i l
  | .inr (.inr i) => plane false i l

def half (n j : ℕ) (b axis : Bool) (i a : Fin k) : ℚ :=
  if i = a then sign b * edge n axis 0 (List.range (n+1)).tail j / 2 else 0

def halfQ (n j : ℕ) (b : Bool) (a : Fin k) : Ax (Fin k) → ℚ
  | .inl _ => 0
  | .inr (.inl i) => half n j b true i a
  | .inr (.inr i) => half n j b false i a

def coefficient (e : ℕ) (axis : Ax (Fin k)) : Items k n → ℚ
  | .inl _ => Sum.elim (fun _ => 1) (fun _ => 0) axis
  | .inr (.inl (a,j,b)) => halfQ n j b a axis
  | .inr (.inr l) => scale n e * capQ l axis

lemma cast_floor (x : ℚ) : ⌊(x:ℝ)⌋ = ⌊x⌋ := by
  rw [Int.floor_eq_iff]
  constructor
  · exact_mod_cast Int.floor_le x
  · exact_mod_cast Int.lt_floor_add_one x
lemma cast_ceil (x : ℚ) : ⌈(x:ℝ)⌉ = ⌈x⌉ := by
  rw [Int.ceil_eq_iff]
  constructor
  · exact_mod_cast (Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)).1
  · exact_mod_cast Int.le_ceil x
lemma cast_edge (n x j : ℕ) (axis : Bool) (ys : List ℕ) :
    (edge n axis x ys j:ℝ) = edgeVal (if axis then 1 else 0) (if axis then 0 else 1)
      (par n 0) (par n x) (ys.map (par n)) j := by
  induction ys generalizing x with
  | nil => cases axis <;> simp [edge,edgeVal,proj,par,coord]
  | cons y ys ih =>
    simp only [edge,edgeVal,List.map_cons,List.length_map]
    split
    · cases axis <;> simp [coord,proj,par]
    · exact ih y
lemma cast_gap (n : ℕ) : (gap n:ℝ) = η n := by simp [gap,η]
lemma cast_scale (n e : ℕ) : (scale n e:ℝ) = η n/(100*((e:ℝ)+1)^2) := by simp [scale,cast_gap]
lemma cast_label (l : Lab n) (axis : Bool) :
    ((sign l.2 * coord n l.1 axis:ℚ):ℝ) = if axis then X l else Y l := by
  rcases l with ⟨a,b⟩
  cases b <;> cases axis <;> simp [X,Y,sign,coord,signedProj,point,proj,par]
noncomputable def idx (a : Ax (Fin k)) := Fintype.equivFin (Ax (Fin k)) a
lemma cast_cap (l : Link k n) (a : Ax (Fin k)) : (capQ l a:ℝ) = cap l (idx a) := by
  rcases a with t|i|i
  · simp [idx,vec,capQ,cap,cast_gap]
  all_goals simp only [capQ,plane, Rat.cast_add,apply_ite (Rat.cast : ℚ → ℝ),cast_label]
  all_goals simp [idx,cap,vec,sparse]
lemma cast_half (j : Fin ((arcList n).tail.length+1)) (b : Bool) (a : Fin k) (i : Ax (Fin k)) :
    (halfQ n j b a i:ℝ) = piece (par n 0) (arcList n).tail a j b (idx i) := by
  have tm : (arcList n).tail = ((List.range (n+1)).tail.map (par n)) := by
    unfold arcList
    cases List.range (n+1) <;> rfl
  have h (axis : Bool) := cast_edge n 0 j.val axis (List.range (n+1)).tail
  rcases i with t|i|i <;> cases b <;>
    simp [halfQ,half,sign,piece,vec,idx,tm] <;>
    split_ifs <;> simp_all

lemma cast_coefficient (e : ℕ) (a : Ax (Fin k)) (h : Items k n) :
    (coefficient e a h:ℝ) =
    matrix (par n 0) (arcList n).tail Finset.univ cap
      (η n/(100*((e:ℝ)+1)^2)) (idx a) h := by
  rcases h with u|⟨c,j,b⟩|l
  · rcases a with t|i|i <;> simp [matrix,coefficient,vec,idx]
  · exact cast_half j b c a
  · simp [coefficient,cast_cap,cast_scale,matrix]

def tableEntry (n e r m : ℕ) (a : Ax (Fin k)) (h : Items k n) : ℤ :=
  ⌊(Dnat n e r m:ℚ)*coefficient e a h⌋
lemma table_correct (e : ℕ) (a : Ax (Fin k)) (h : Items k n) :
    tableEntry n e (Dim (Fin k)) (count k n) a h =
    lookup k n e (idx a) (.inl h) := by
  unfold tableEntry
  rw [← cast_floor,Rat.cast_mul,Rat.cast_natCast,cast_coefficient]
  rfl
#print axioms table_correct
