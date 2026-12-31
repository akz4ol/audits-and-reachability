import Clique
namespace Audit
noncomputable section
open Finset
def cutpoint (r m : ℕ) (T c : ℝ) (K : ℤ) :=
  let Z := 2*(r:ℝ)+1/T
  (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m)

lemma enough {r m P c T : ℝ} (rm : 1 ≤ r) (mm : 1 ≤ m) (pp : 1 ≤ P)
    (hc : c = 1000*(r+1)*(m+1)^4*P^4) (ht : T = 2*m*c) :
    P^2+1 ≤ c ∧ c ≤ T ∧ P ≤ c := by
  have a : 1 ≤ (m+1)^4 := one_le_pow₀ (by linarith)
  have b : 2 ≤ 1000*(r+1)*(m+1)^4 := by nlinarith
  have d : P^2 ≤ P^4 := by nlinarith [sq_nonneg (P^2-1)]
  have f : P^2+1 ≤ c := by linarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ P^4),
    (show (1:ℝ) ≤ P^2 by nlinarith)]
  exact ⟨f,by nlinarith,by nlinarith⟩

lemma legal_beta {r m : ℕ} {K : ℤ} {T c : ℝ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hk : 1 ≤ K) (ku : (K:ℝ) ≤ c) (ht : c ≤ T) :
    0 < cutpoint r m T c K ∧ cutpoint r m T c K ≤ 1 := by
  have a : (1:ℝ) ≤ K := by exact_mod_cast hk
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have cp : 0 < c := by linarith
  have tp : 0 < T := by linarith
  let Z := 2*(r:ℝ)+1/T
  have zp : 1 ≤ Z := by unfold Z; linarith [show 0 < 1/T by positivity]
  have z : 0 < Z := by linarith
  have v : 1 ≤ (T+c)/T := (one_le_div tp).mpr (by linarith)
  have p : (T+c)/T ≤ ((T+c)/T)^m := le_self_pow₀ v (by omega)
  have k : 0 < (K:ℝ)-1/2 := by linarith
  change 0 < (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m) ∧ (Z+((K:ℝ)-1/2)/T^2)/(Z*((T+c)/T)^m) ≤ 1
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left p z.le)
  have u : 1 ≤ Z*T := one_le_mul_of_one_le_of_one_le zp (by linarith)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right u cp.le]

lemma K_limit {k n : ℕ} (G : Finset (Link k n)) {D : ℝ} (_hd : 1 ≤ D) :
    (↑⌈D^2*(high G + low G)/2⌉:ℝ) ≤ (D*(k+1))^2+1 := by
  have a : (Fintype.card (Pair k):ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (show Fintype.card (Pair k) ≤ k^2 by
      simpa [pow_two] using (Fintype.card_le_of_injective
        (fun p : Pair k => p.val) Subtype.val_injective))
  obtain ⟨tp,tu,_⟩ := tau_small G
  obtain ⟨p,q⟩ := eta_bounds n
  have z : 2*tau G*η n ≤ 1 := by nlinarith
  have v : high G+low G ≤ 2*((k:ℝ)+1)^2 := by
    unfold high low
    linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pair k))),
      Nat.cast_nonneg (α := ℝ) k, mul_pos tp p]
  linarith [Int.ceil_lt_add_one (D^2*(high G+low G)/2),mul_le_mul_of_nonneg_left v (sq_nonneg D)]

lemma scale_P {k m : ℕ} {D : ℝ} (hd : 1 ≤ D) :
    D*((k:ℝ)+1) ≤ m+1+(Dim (Fin k):ℝ)*(2*D+1)^2 := by
  rw [dim_eq]; push_cast
  have h : D ≤ (2*D+1)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) m,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (2*D+1))]

def binom {H : Type} [Fintype H] [DecidableEq H] (T c : ℕ) (u : H → ℤ) (xs : List H) :=
  ∏ h, ((((T:ℤ)+u h).toNat.choose (xs.count h):ℝ)/(T+c).choose (xs.count h))
theorem valid_counts {H : Type} [Fintype H] [DecidableEq H] (T c m : ℕ) (u : H → ℤ)
    (ct : c ≤ T) (bd : ∀ h, |(u h:ℝ)| + m ≤ c) :
    (∀ h, m ≤ ((T:ℤ)+u h).toNat ∧ ((T:ℤ)+u h).toNat ≤ T+c) ∧
    ∀ xs : List H, xs.length = m → draw T c (fun h => u h) xs = binom T c u xs := by
  have b (h : H) : |u h|+(m:ℤ) ≤ c := by exact_mod_cast bd h
  have g (h : H) := abs_le.mp (show |u h| ≤ (c:ℤ)-m by linarith [b h])
  have ok (h : H) : m ≤ ((T:ℤ)+u h).toNat ∧ ((T:ℤ)+u h).toNat ≤ T+c := by specialize g h; omega
  refine ⟨ok,fun xs len => ?_⟩
  by_cases em : Nonempty H
  · obtain ⟨h⟩ := em
    apply hypergeom T c _ (T+c) (fun h => ((T:ℤ)+u h).toNat) (by push_cast; rfl)
    · intro i
      have hi : 0 ≤ (T:ℤ)+u i := by specialize g i; omega
      rw [← Int.cast_natCast (R := ℝ) T,← Int.cast_add,← Int.cast_natCast (R := ℝ) (Int.toNat _),
        Int.toNat_of_nonneg hi]
    · rw [len]; exact (ok h).1.trans (ok h).2
    · intro i; rw [len]; exact (ok i).1
  · have : IsEmpty H := not_nonempty_iff.mp em
    cases xs with
    | nil => simp [draw,binom,levels]
    | cons i _ => exact isEmptyElim i
#print axioms valid_counts
#print axioms legal_beta
