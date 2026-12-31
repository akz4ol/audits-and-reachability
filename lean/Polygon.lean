import Caps
namespace Audit
noncomputable section
def proj (a b x : ℝ) := a*((1-x^2)/(1+x^2))+b*(2*x/(1+x^2))
def slope (a b x y : ℝ) := b*(1-x*y)-a*(x+y)
def variation (a b s x : ℝ) : List ℝ → ℝ
  | [] => |-proj a b s - proj a b x|
  | y::ys => |proj a b y-proj a b x| + variation a b s y ys

lemma signEdge {a b x y : ℝ} (h : x ≤ y) :
    (0 ≤ slope a b x y → proj a b x ≤ proj a b y) ∧
    (slope a b x y ≤ 0 → proj a b y ≤ proj a b x) := by
  have id : proj a b y - proj a b x = 2*(y-x)*slope a b x y/((1+x^2)*(1+y^2)) := by
    unfold proj slope
    field_simp
    ring
  constructor
  · intro hp
    rw [← sub_nonneg,id]
    exact div_nonneg (mul_nonneg (by linarith) hp) (by positivity)
  · intro hn
    rw [← sub_nonpos,id]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hn)
      (by positivity)

def arc (x : ℝ) := 0 ≤ x ∧ x ≤ 1/2
lemma proj_pos {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : arc x) : 0 ≤ proj a b x := by
  obtain ⟨h,k⟩ := hx
  have p : 0 ≤ 1-x^2 := by nlinarith
  unfold proj
  positivity

lemma descending {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : arc s)
    (ys : List ℝ) (x : ℝ) (order : (x::ys).Pairwise (· ≤ ·))
    (ok : ∀ y ∈ x::ys, arc y) (down : ∀ y ∈ ys, slope a b x y ≤ 0) :
    variation a b s x ys = proj a b x + proj a b s := by
  induction ys generalizing x with
  | nil =>
    rw [variation,abs_of_nonpos (by linarith [proj_pos ha hb hs,proj_pos ha hb (ok x (by simp))])]
    ring
  | cons y ys ih =>
    rw [List.pairwise_cons] at order
    rw [List.forall_mem_cons] at ok
    have xy := order.1 y (by simp)
    have fall := down y (by simp)
    have next (z) (hz : z ∈ ys) : slope a b y z ≤ 0 := by
      have x0 := ok.1.1
      have z0 := (ok.2 z (by simp [hz])).1
      have yz := (List.pairwise_cons.mp order.2).1 z hz
      unfold slope at *
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (xy.trans yz)),
        mul_nonneg (mul_nonneg hb (ok.2 y (by simp)).1) (sub_nonneg.mpr (xy.trans yz))]
    rw [variation,ih y order.2 ok.2 next,abs_of_nonpos (sub_nonpos.mpr ((signEdge xy).2 fall))]
    ring

lemma upper_arc {a b s M : ℝ} (hb : 0 ≤ b) (hs : arc s) (endpt : -proj a b s ≤ M)
    (ys : List ℝ) (x : ℝ) (order : (x::ys).Pairwise (· ≤ ·))
    (ok : ∀ y ∈ x::ys, arc y) (cap : ∀ y ∈ x::ys, proj a b y ≤ M) :
    variation a b s x ys ≤ 2*M-proj a b x+proj a b s := by
  induction ys generalizing x with
  | nil =>
    rw [variation,abs_le]
    constructor <;> linarith [cap x (by simp)]
  | cons y ys ih =>
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp order
    have xy := ord y (by simp)
    rw [List.forall_mem_cons] at ok cap
    rcases le_or_gt 0 (slope a b x y) with up|dn
    · rw [variation,abs_of_nonneg (sub_nonneg.mpr ((signEdge xy).1 up))]
      linarith [ih y tail ok.2 cap.2]
    · obtain ⟨x0,x1⟩ := ok.1
      obtain ⟨y0,y1⟩ := ok.2 y (by simp)
      have ha : 0 ≤ a := by
        by_contra! h
        unfold slope at dn
        nlinarith [mul_nonneg hb (show 0 ≤ 1-x*y by nlinarith),
          mul_nonpos_of_nonpos_of_nonneg h.le (add_nonneg x0 y0)]
      have down (z) (hz : z ∈ y::ys) : slope a b x z ≤ 0 := by
        have yz : y ≤ z := by
          rcases List.mem_cons.mp hz with rfl|h
          · exact le_rfl
          · exact (List.pairwise_cons.mp tail).1 z h
        unfold slope at *
        nlinarith [mul_nonneg ha (sub_nonneg.mpr yz),
          mul_nonneg (mul_nonneg hb x0) (sub_nonneg.mpr yz)]
      rw [descending ha hb hs _ _ order (List.forall_mem_cons.mpr ok) down]
      linarith [cap.1]

theorem polygon_support (a b s M : ℝ) (ys : List ℝ)
    (order : (s::ys).Pairwise (· ≤ ·)) (ok : ∀ y ∈ s::ys, arc y)
    (cap : ∀ y ∈ s::ys, |proj a b y| ≤ M) : variation a b s s ys / 2 ≤ M := by
  have hs := ok s (by simp)
  have h := abs_le.mp (cap s (by simp))
  rcases le_total 0 b with hb|hb
  · have k := upper_arc hb hs (by linarith : -proj a b s ≤ M) ys s order ok
      (fun y hy => (abs_le.mp (cap y hy)).2)
    linarith
  · have inv (x) : proj (-a) (-b) x = -proj a b x := by unfold proj; ring
    have eq (l : List ℝ) (x) : variation (-a) (-b) s x l = variation a b s x l := by
      induction l generalizing x with
      | nil => rw [variation,variation,inv,inv]; rw [show - -proj a b s - -proj a b x = -(-proj a b s-proj a b x) by ring,abs_neg]
      | cons y l ih =>
        rw [variation,variation,ih,inv,inv,show -proj a b y - -proj a b x = -(proj a b y-proj a b x) by ring,abs_neg]
    have k := upper_arc (neg_nonneg.mpr hb) hs (by rw [inv]; linarith : -proj (-a) (-b) s ≤ M)
      ys s order ok (fun y hy => by rw [inv]; linarith [abs_le.mp (cap y hy)])
    rw [eq] at k
    linarith
#print axioms polygon_support
