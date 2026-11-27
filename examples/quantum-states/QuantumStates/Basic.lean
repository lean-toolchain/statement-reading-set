import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
A toy library in the style of a physics formalization: custom structures, instances and
notation built on top of Mathlib.
-/

namespace QuantumStates

/-- A probability: a real number in `[0, 1]`. -/
structure Prob where
  val : ℝ
  nonneg : 0 ≤ val
  le_one : val ≤ 1

instance : Coe Prob ℝ := ⟨Prob.val⟩

/-- A finite probability distribution. -/
structure Distribution (n : ℕ) where
  p : Fin n → Prob
  sum_one : ∑ i, (p i : ℝ) = 1

/-- Pointwise mixing of two distributions with weight `t`. -/
noncomputable def Distribution.mixVal {n : ℕ} (t : Prob) (d e : Distribution n) (i : Fin n) : ℝ :=
  t * d.p i + (1 - t) * e.p i

/-- `mix⟨t; d, e⟩` mixes two distributions with weight `t`. -/
notation "mix⟨" t "; " d ", " e "⟩" => Distribution.mixVal t d e

end QuantumStates
