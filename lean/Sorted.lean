import Greedy
import Binomial
namespace Audit
open Finset
noncomputable section
variable {H : Type} [DecidableEq H]

def Best (m : H × ℕ → ℝ) (x y : H × ℕ) :=
  m y ≤ m x ∧ (m y = m x → x.2 ≤ y.2)

def winner (m : H × ℕ → ℝ) (D : Finset (H × ℕ)) (hd : D.Nonempty) :
    {a // a ∈ D ∧ ∀ y ∈ D, Best m a y} := by
  classical
  apply Classical.indefiniteDescription
  obtain ⟨x,hx,hi⟩ := exists_max_image D m hd
  obtain ⟨a,ha,lo⟩ := exists_min_image (D.filter fun a => m a = m x) Prod.snd
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨ad,ae⟩ := mem_filter.mp ha
  exact ⟨a,ad,fun y hy => ⟨ae.symm ▸ hi y hy,fun e => lo _ (mem_filter.mpr ⟨hy,e.trans ae⟩)⟩⟩

def takeTop (m : H × ℕ → ℝ) (U : Finset (H × ℕ)) : ℕ → Finset (H × ℕ)
  | 0 => ∅
  | k+1 =>
    let S := takeTop m U k
    let D := U \ S
    if h : D.Nonempty then
      insert (winner m D h).val S
    else S

theorem take_spec (m : H × ℕ → ℝ) (U : Finset (H × ℕ)) (k : ℕ) (le : k ≤ U.card) :
    takeTop m U k ⊆ U ∧ (takeTop m U k).card = k ∧
    ∀ x ∈ takeTop m U k, ∀ y ∈ U, y ∉ takeTop m U k → Best m x y := by
  induction k with
  | zero => simp [takeTop]
  | succ k ih =>
    obtain ⟨sub,sz,top⟩ := ih (by omega)
    have hd : (U \ takeTop m U k).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset sub,sz]; omega
    rw [takeTop]
    rw [dif_pos hd]
    obtain ⟨ha,win⟩ := (winner m _ hd).property
    obtain ⟨au,an⟩ := mem_sdiff.mp ha
    refine ⟨insert_subset au sub,by rw [card_insert_of_notMem an,sz],?_⟩
    intro x hx y hy hn
    rw [mem_insert,not_or] at hn
    rcases mem_insert.mp hx with rfl|h
    · exact win y (mem_sdiff.mpr ⟨hy,hn.2⟩)
    · exact top _ h y hy hn.2

def initial (S : Finset (H × ℕ)) := ∀ h i j, i < j → (h,j) ∈ S → (h,i) ∈ S
def admissible (N : H → ℕ) (S : Finset (H × ℕ)) := ∀ z ∈ S, z.2 < N z.1

theorem sorted_prefix (N : H → ℕ) (U : Finset (H × ℕ)) (k : ℕ) (le : k ≤ U.card)
    (full : ∀ z, z ∈ U ↔ z.2 < N z.1) (m : H × ℕ → ℝ)
    (mon : ∀ h i j, i ≤ j → j < N h → m (h,j) ≤ m (h,i)) :
    initial (takeTop m U k) := by
  obtain ⟨sub,_,top⟩ := take_spec m U k le
  apply prefix_feasible _ N (fun h i => m (h,i)) mon (fun z hz => (full z).mp (sub hz))
  intro h i j lt hj hi
  have hu : j < N h := (full (h,j)).mp (sub hj)
  have t := top _ hj (h,i) ((full _).mpr (lt.trans hu)) hi
  exact lt_of_le_of_ne t.1 (fun eq => lt.not_ge (t.2 eq))

theorem choose_prefix (N s x : ℕ) (hx : x ≤ N) :
    (∏ l ∈ range x, ratio N s l) = ((N-s).choose x : ℝ) / N.choose x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [prod_range_succ,ih (by omega)]
    by_cases h : x ≤ N-s
    · rw [choose_step h hx,mul_comm]
      simp only [ratio,Nat.cast_sub h,Nat.cast_sub (show x ≤ N by omega)]
    · simp [Nat.choose_eq_zero_of_lt (show N-s < x by omega),
        Nat.choose_eq_zero_of_lt (show N-s < x+1 by omega)]
#print axioms take_spec
#print axioms sorted_prefix
#print axioms choose_prefix
