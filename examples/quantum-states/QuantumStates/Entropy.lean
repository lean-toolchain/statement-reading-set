import QuantumStates.Basic

namespace QuantumStates

/-- Shannon entropy term `-x log x`. -/
noncomputable def negMulLog' (x : ℝ) : ℝ := -x * Real.log x

/-- Shannon entropy of a distribution. -/
noncomputable def entropy {n : ℕ} (d : Distribution n) : ℝ := ∑ i, negMulLog' (d.p i)

/-- Entropy is nonnegative. -/
theorem entropy_nonneg {n : ℕ} (d : Distribution n) : 0 ≤ entropy d := by
  sorry

/-- Mixing stays within the unit interval. -/
theorem mix_le_one {n : ℕ} (t : Prob) (d e : Distribution n) (i : Fin n) : mix⟨t; d, e⟩ i ≤ 1 := by
  sorry

/-- A statement that only uses Mathlib. -/
theorem log_one_eq : Real.log 1 = 0 := Real.log_one

end QuantumStates
