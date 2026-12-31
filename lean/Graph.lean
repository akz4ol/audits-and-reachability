import Selector
namespace SpaceBound
variable {k b t p : ℕ}
inductive V (b t : ℕ)
  | branch (depth number : ℕ)
  | chain (leaf : Fin b) (index : ℕ)
  | sink (target : Fin t)
  deriving DecidableEq
open V
def place (k : ℕ) (v : Fin b) : ℕ → V b t
  | 0 => branch k v.val
  | i+1 => chain v i
abbrev Exits (b t : ℕ) := Fin b → ℕ → Fin t → Prop
inductive Edge (k p : ℕ) (E : Exits b t) : V b t → V b t → Prop
  | descend (i y : ℕ) (lt : i < k) (ok : y < 2^(i+1)) :
      Edge k p E (branch i (y/2)) (branch (i+1) y)
  | step (v : Fin b) (i : ℕ) (lt : i < p) :
      Edge k p E (place k v i) (place k v (i+1))
  | finish (v : Fin b) (i : ℕ) (j : Fin t) (ok : E v i j) :
      Edge k p E (place k v i) (sink j)
def cuts (k p : ℕ) (u : Fin b) (h : ℕ) : Finset (V b t × V b t) :=
  let S := (Finset.range k).image fun i =>
    (branch i (sibling k u i / 2),branch (i+1) (sibling k u i))
  if h < p then insert (place k u h,place k u (h+1)) S else S

lemma budget (u : Fin b) (h : ℕ) : (cuts (t := t) k p u h).card ≤ k+1 := by
  unfold cuts
  dsimp
  split
  · apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    exact Finset.card_image_le.trans (Finset.card_range _).le
  · exact (Finset.card_image_le.trans (Finset.card_range _).le).trans (by omega)

lemma descend_live (u : Fin b) (h i y : ℕ) (lt : i < k) :
    ((branch i (y/2),branch (i+1) y) ∉ cuts (t := t) k p u h) ↔ y ≠ sibling k u i := by
  unfold cuts
  dsimp
  split <;> simp [place]
  all_goals constructor <;> grind

lemma place_inj {v u : Fin b} {i h : ℕ} :
    place (t := t) k v i = place k u h ↔ v = u ∧ i = h := by
  cases i <;> cases h <;> simp [place,Fin.ext_iff]

lemma step_live (u v : Fin b) (h i : ℕ) (lt : i < p) :
    ((place k v i,place k v (i+1)) ∉ cuts (t := t) k p u h) ↔
    i ≠ (if v = u then h else p) := by
  unfold cuts
  dsimp
  split <;> simp [place] <;> split <;> grind

lemma finish_live (u v : Fin b) (h i : ℕ) (j : Fin t) :
    (place k v i,sink j) ∉ cuts k p u h := by
  unfold cuts
  dsimp
  split <;> simp [place]

inductive Reach (k p : ℕ) (E : Exits b t) (F : Finset (V b t × V b t)) : V b t → Prop
  | start : Reach k p E F (branch 0 0)
  | next {x y} : Reach k p E F x → Edge k p E x y → (x,y) ∉ F → Reach k p E F y

def valid (k p : ℕ) (E : Exits b t) (u : Fin b) (h : ℕ) : V b t → Prop
  | branch i y => Tree k u i y
  | chain v i => v = u ∧ Threshold.Prefix p h (i+1)
  | sink j => ∃ i, Threshold.Prefix p h i ∧ E u i j

lemma at_place (size : b = 2^k) (E : Exits b t) (u v : Fin b) (h i : ℕ) :
    valid k p E u h (place k v i) ↔ v = u ∧ Threshold.Prefix p h i := by
  cases i with
  | zero => simp [place,valid,isolated size,Threshold.prefix_iff]
  | succ => rfl

lemma sound (size : b = 2^k) (E : Exits b t) (u : Fin b) (h : ℕ) {y}
    (a : Reach k p E (cuts k p u h) y) : valid k p E u h y := by
  induction a with
  | start => exact Tree.root
  | next _ e live ih =>
    cases e with
    | descend i y lt _ => exact Tree.step ih lt ((descend_live u h i y lt).mp live)
    | step v i lt =>
      obtain ⟨rfl,hr⟩ := (at_place size E u v h i).mp ih
      have l := (step_live _ _ _ _ lt).mp live
      rw [if_pos rfl] at l
      exact ⟨rfl,Threshold.Prefix.step hr lt l⟩
    | finish v i j ok =>
      obtain ⟨rfl,hr⟩ := (at_place size E u v h i).mp ih
      exact ⟨i,hr,ok⟩

lemma route_live (size : b = 2^k) (E : Exits b t) (u : Fin b) (h i y : ℕ)
    (a : Tree k u i y) : Reach k p E (cuts k p u h) (branch i y) := by
  induction a with
  | root => exact .start
  | @step i y prev lt ne ih =>
    have bound : y < 2^(i+1) := by
      have eq := ((route size u _ _).mp (Tree.step prev lt ne)).2
      rw [eq,node,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,show i+1+(k-(i+1)) = k by omega,← size]
      exact u.isLt
    exact .next ih (.descend _ _ lt bound) ((descend_live _ _ _ _ lt).mpr ne)

theorem graph_cut (size : b = 2^k) (E : Exits b t) (u : Fin b) (h : ℕ) (j : Fin t) :
    Reach k p E (cuts k p u h) (sink j) ↔ ∃ i, Threshold.Prefix p h i ∧ E u i j := by
  constructor
  · exact fun a => sound size E u h a
  · rintro ⟨i,a,e⟩
    have path : Reach k p E (cuts k p u h) (place k u i) := by
      clear e
      induction a with
      | start => exact route_live size E u h _ _ ((isolated size u u).mpr rfl)
      | step _ lt n ih => exact .next ih (.step _ _ lt) ((step_live _ _ _ _ lt).mpr (by simpa))
    exact .next path (.finish _ _ _ e) (finish_live _ _ _ _ _)
#print axioms graph_cut
#print axioms budget
