import Compile

namespace ParamCost

-- Cost accounting independent of the machine used to realize a map.
structure Problem where
  input : Type
  yes : input → Prop
  size : input → ℕ
  param : input → ℕ

structure Budget (P Q : Problem) where
  run : P.input → Q.input
  time : P.input → ℕ
  factor : ℕ → ℕ
  degree : ℕ
  bound : ℕ → ℕ
  monoF : Monotone factor
  monoB : Monotone bound
  correct : ∀ x, P.yes x ↔ Q.yes (run x)
  param : ∀ x, Q.param (run x) ≤ bound (P.param x)
  cost : ∀ x, time x + (Q.size (run x)+1) ≤ factor (P.param x)*(P.size x+1)^degree

variable {P Q R : Problem}
def compose (a : Budget P Q) (b : Budget Q R) : Budget P R where
  run := b.run ∘ a.run
  time := fun x => a.time x + b.time (a.run x)
  factor := fun k => a.factor k + b.factor (a.bound k) * a.factor k ^ b.degree
  degree := a.degree + a.degree*b.degree
  bound := b.bound ∘ a.bound
  monoF := by
    intro x y h
    exact Nat.add_le_add (a.monoF h) (Nat.mul_le_mul (b.monoF (a.monoB h))
      (Nat.pow_le_pow_left (a.monoF h) _))
  monoB := b.monoB.comp a.monoB
  correct := fun x => (a.correct x).trans (b.correct _)
  param := fun x => (b.param _).trans (b.monoB (a.param x))
  cost := by
    intro x
    have ha := a.cost x
    have hb := b.cost (a.run x)
    let N := P.size x+1
    let k := P.param x
    have size : Q.size (a.run x)+1 ≤ a.factor k*N^a.degree :=
      (Nat.le_add_left _ _).trans ha
    have first : a.time x ≤ a.factor k*N^(a.degree+a.degree*b.degree) :=
      ((Nat.le_add_right _ _).trans ha).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    have next := hb.trans (Nat.mul_le_mul (b.monoF (a.param x))
      (Nat.pow_le_pow_left size b.degree))
    rw [mul_pow,← pow_mul,← mul_assoc] at next
    have last := next.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (show 0 < N by unfold N; omega) (Nat.le_add_left (a.degree*b.degree) a.degree)))
    simp only [Function.comp_apply,add_mul,add_assoc]
    exact Nat.add_le_add first last

theorem transfer (a : Budget P Q) (b : Budget Q R) (x : P.input) :
    (P.yes x ↔ R.yes (b.run (a.run x))) ∧
    a.time x + b.time (a.run x) ≤
      (a.factor (P.param x) + b.factor (a.bound (P.param x))*a.factor (P.param x)^b.degree)*
        (P.size x+1)^(a.degree+a.degree*b.degree) :=
  ⟨(compose a b).correct x,(Nat.le_add_right _ _).trans ((compose a b).cost x)⟩
#print axioms transfer
