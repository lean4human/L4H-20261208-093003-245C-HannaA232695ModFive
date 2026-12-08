-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232695Congruences

open PowerSeries
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity (Agree agree_X agree_pow)
open D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction (exists_unique_fixed)
open D5.S1.Recurrence.Residue.IntegralEGFComposition (eCoeff)

private noncomputable def substitutionArgument (A : PowerSeries ℚ) : PowerSeries ℚ :=
  X * (PowerSeries.derivative (R := ℚ) A) ^ 5

/-- Take the formal primitive of the substituted series, with value one at zero. -/
private noncomputable def normalizedPrimitive (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => coeff n (A.subst (substitutionArgument A)) / ((n : ℚ) + 1)

private theorem substitutionArgument_agree {d : ℕ} {A B : PowerSeries ℚ}
    (h : Agree d A B) : Agree d (substitutionArgument A) (substitutionArgument B) := by
  cases d with
  | zero =>
    intro n hn
    exact (Nat.not_lt_zero n hn).elim
  | succ d =>
    have hDerivative : Agree d (PowerSeries.derivative (R := ℚ) A)
        (PowerSeries.derivative (R := ℚ) B) := by
      intro n hn
      rw [coeff_derivative, coeff_derivative, h (n + 1) (Nat.succ_lt_succ hn)]
    exact agree_X (agree_pow hDerivative 5)

private theorem normalizedPrimitive_agree {d : ℕ} {A B : PowerSeries ℚ}
    (h : Agree d A B) : Agree (d + 1) (normalizedPrimitive A) (normalizedPrimitive B) := by
  have hSubstitution := D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.agree_subst
    (by simp [substitutionArgument] : constantCoeff (substitutionArgument A) = 0)
    (by simp [substitutionArgument] : constantCoeff (substitutionArgument B) = 0)
    (show D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.Agree d A B from h)
    (substitutionArgument_agree h)
  intro n hn
  cases n with
  | zero => simp [normalizedPrimitive]
  | succ n =>
    simpa only [normalizedPrimitive, coeff_mk] using
      congrArg (fun q : ℚ => q / ((n : ℚ) + 1)) (hSubstitution n (Nat.lt_of_succ_lt_succ hn))

private theorem isSolution_iff_fixed {A : PowerSeries ℚ} :
    HannaA232695ModFive.IsSolution A ↔ constantCoeff A = 1 ∧ A = normalizedPrimitive A := by
  have hNonzero (n : ℕ) : (n : ℚ) + 1 ≠ 0 := by positivity
  constructor
  · rintro ⟨hConstant, hEquation⟩
    refine ⟨hConstant, ?_⟩
    ext n
    cases n with
    | zero => simpa [normalizedPrimitive, coeff_zero_eq_constantCoeff] using hConstant
    | succ n =>
      rw [normalizedPrimitive, coeff_mk, eq_div_iff (hNonzero n), ← coeff_derivative]
      exact congrArg (coeff n) hEquation
  · rintro ⟨hConstant, hFixed⟩
    refine ⟨hConstant, ?_⟩
    ext n
    have hCoeff := congrArg (coeff (n + 1)) hFixed
    rw [normalizedPrimitive, coeff_mk] at hCoeff
    rw [coeff_derivative, hCoeff, div_mul_cancel₀ _ (hNonzero n)]
    rfl

theorem hannaA232695_normalized_existsUnique : ∃! A : PowerSeries ℚ, HannaA232695ModFive.IsSolution A := by
  obtain ⟨A, hConstant, hFixed, hUnique⟩ := exists_unique_fixed normalizedPrimitive
    (fun B _ => by simp [normalizedPrimitive])
    (fun _ _ _ h => normalizedPrimitive_agree h)
  refine ⟨A, isSolution_iff_fixed.mpr ⟨hConstant, hFixed⟩, ?_⟩
  intro B hB
  obtain ⟨hBConstant, hBFixed⟩ := isSolution_iff_fixed.mp hB
  exact hUnique B hBConstant hBFixed

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨A, hA, _⟩ := hannaA232695_normalized_existsUnique
  obtain ⟨a, hInteger, hModFive, _⟩ :=
    D5.S1.Recurrence.Residue.HannaA232695Congruences.result A hA
  exact ⟨A, hA, a, fun n => by simpa only [eCoeff] using hInteger n, hModFive⟩
