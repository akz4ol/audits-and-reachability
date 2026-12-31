import Valid
namespace Audit
noncomputable section
open Finset Classical
def diagonalInt {r : ℕ} {H : Type} (a : Fin r → H → ℤ) (h : H) : ℤ := ∑ j, a j h ^ 2
lemma cast_diag {r : ℕ} {H : Type} (a : Fin r → H → ℤ) (h : H) :
    (diagonalInt a h:ℝ) = energy a h := by simp [diagonalInt,energy]

structure Instance (r m : ℕ) (H : Type) where
  T : ℕ
  c : ℕ
  K : ℤ
  a : Fin r → H → ℤ

namespace Instance
variable {r m : ℕ} {H : Type} [Fintype H] [DecidableEq H]
def legal (x : Instance r m H) :=
  1 ≤ m ∧ 0 < x.T ∧ 0 < x.c ∧
  (0 < cutpoint r m x.T x.c x.K ∧ cutpoint r m x.T x.c x.K ≤ 1) ∧
  ∀ u : H → ℤ, (u = diagonalInt x.a ∨ ∃ j, u = x.a j ∨ u = fun h => -x.a j h) →
  ∀ h, m ≤ ((x.T:ℤ)+u h).toNat ∧ ((x.T:ℤ)+u h).toNat ≤ x.T+x.c

def accepts (x : Instance r m H) :=
  ∃ ys : List H, ys.length = m ∧ cutpoint r m x.T x.c x.K ≤
    ((∑ j, (binom x.T x.c (x.a j) ys + binom x.T x.c (fun h => -x.a j h) ys)) +
      1/(x.T:ℝ)*binom x.T x.c (diagonalInt x.a) ys)/(2*r+1/(x.T:ℝ))

theorem convert_draws (x : Instance r m H) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (ct : x.c ≤ x.T) (hk : 1 ≤ x.K) (ku : x.K ≤ (x.c:ℤ))
    (ha : ∀ j h, |(x.a j h:ℝ)|+m ≤ x.c) (hb : ∀ h, |energy x.a h|+m ≤ x.c) :
    x.legal ∧ (x.accepts ↔ ∃ ys : List H, ys.length = m ∧
      cutpoint r m x.T x.c x.K ≤ risk x.T x.c x.a (energy x.a) ys) := by
  have d := valid_counts x.T x.c m (diagonalInt x.a) ct (by simpa [cast_diag] using hb)
  have u (j) := valid_counts x.T x.c m (x.a j) ct (ha j)
  have v (j) := valid_counts x.T x.c m (fun h => -x.a j h) ct (by simpa using ha j)
  refine ⟨⟨hm,by omega,by omega,legal_beta hr hm hk (by exact_mod_cast ku) (by exact_mod_cast ct),?_⟩,?_⟩
  · rintro f (rfl|⟨j,rfl|rfl⟩)
    · exact d.1
    · exact (u j).1
    · exact (v j).1
  · unfold accepts
    apply exists_congr
    intro ys
    apply and_congr_right
    intro len
    have e := d.2 ys len
    have f (j) := (v j).2 ys len
    simp only [cast_diag] at e
    simp only [Int.cast_neg] at f
    simp only [risk,e,f,fun j => (u j).2 ys len]
end Instance

def Dnat (n e r m : ℕ) := 640000*(r+1)*(m+1)^2*(e+1)^2*(n+1)^4
def Pnat (m r D : ℕ) := m+1+r*(2*D+1)^2
def Cnat (m r D : ℕ) := 1000*(r+1)*(m+1)^4*(Pnat m r D)^4

lemma integral {k n : ℕ} (G : Finset (Link k n)) (r m : ℕ) :
    (Dnat n G.card r m:ℝ) = precision G r m := by
  unfold Dnat precision η
  push_cast
  field_simp
  ring

def construct {H : Type} {r : ℕ} (m : ℕ) (v : Fin r → H → ℝ) (D : ℕ) (U V : ℝ) :
    Instance r m (Pad H m) :=
  ⟨2*m*Cnat m r D,Cnat m r D,⌈(D:ℝ)^2*(V+U)/2⌉,padded (rounded D v)⟩

theorem construct_ok {H : Type} [Fintype H] [DecidableEq H] {r m : ℕ}
    (v : Fin r → H → ℝ) (D : ℕ) (U V : ℝ)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hd : 1 ≤ D)
    (bd : ∀ j i, |v j i| ≤ 2)
    (hk : 1 ≤ ⌈(D:ℝ)^2*(V+U)/2⌉)
    (ku : (↑⌈(D:ℝ)^2*(V+U)/2⌉:ℝ) ≤ (Pnat m r D:ℝ)^2+1) :
    (construct m v D U V).legal ∧ ((construct m v D U V).accepts ↔ target m v D U V) := by
  have c : (Cnat m r D:ℝ) = 1000*(r+1)*((m:ℝ)+1)^4*(Pnat m r D:ℝ)^4 := by
    unfold Cnat; push_cast; rfl
  obtain ⟨k,t,p⟩ := enough (by exact_mod_cast hr : (1:ℝ) ≤ r) (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (by exact_mod_cast (show 1 ≤ Pnat m r D by unfold Pnat; omega)) c rfl
  obtain ⟨a,b⟩ := boxes (m := m) (padded (m := m) (rounded D v)) _
    (energy_bound v bd (by exact_mod_cast hd : (1:ℝ) ≤ D))
  have e : (m:ℝ)+1+r*(2*(D:ℝ)+1)^2 ≤ Cnat m r D := by simpa [Pnat] using p
  have h := Instance.convert_draws (construct m v D U V) hr hm
    (by simp only [construct]; exact_mod_cast t) hk
    (by simp only [construct]; exact_mod_cast ku.trans k)
    (fun j i => (a j i).trans e) (fun i => (b i).trans e)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [construct,cutpoint,target,Cnat,Pnat]
  push_cast
  rfl
#print axioms construct_ok
