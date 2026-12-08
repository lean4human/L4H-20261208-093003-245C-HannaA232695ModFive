import Mathlib.RingTheory.PowerSeries.Derivative

/-- The normalized formal equation defining the exponential generating function in A232695. -/
def HannaA232695ModFive.IsSolution (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    PowerSeries.derivative (R := ℚ) A =
      A.subst (PowerSeries.X * (PowerSeries.derivative (R := ℚ) A) ^ 5)

/-- The normalized series has integer exponential coefficients congruent to one modulo five. -/
def wishpool_target_prop : Prop :=
  ∃ A : PowerSeries ℚ, HannaA232695ModFive.IsSolution A ∧
    ∃ a : ℕ → ℤ,
      (∀ n : ℕ, (n.factorial : ℚ) * PowerSeries.coeff n A = (a n : ℚ)) ∧
      (∀ n : ℕ, (5 : ℤ) ∣ a n - 1)
