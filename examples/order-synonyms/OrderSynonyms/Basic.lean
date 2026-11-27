import Mathlib.Order.Basic

/-!
Declarations that are easy to mishandle: type synonyms, private helpers, derived instances,
user names that look like compiler auxiliaries, and a definition trusted through `reviewed.txt`.
-/

namespace OrderSynonyms

/-- The reversed order on a type. Structurally equal to `Id`, but carries its own instance. -/
def Rev (α : Type u) := α

instance (α : Type u) [LE α] : LE (Rev α) := ⟨fun a b => @LE.le α _ b a⟩

/-- Comparison in the reversed order. -/
theorem rev_total (a b : Rev ℕ) : a ≤ b ∨ b ≤ a := by
  sorry

/-- User definitions whose names look like compiler auxiliaries. -/
def eq_three (n : ℕ) : Prop := n = 3
def _internalish (n : ℕ) : Prop := n = 4

private def helper (n : ℕ) : Prop := eq_three n ∨ _internalish n

/-- Public wrapper around a private helper. -/
def Special (n : ℕ) : Prop := helper n

theorem special_three : Special 3 := Or.inl rfl

/-- A small enumeration with derived instances. -/
inductive Level | low | mid | high
  deriving DecidableEq

theorem level_ne : (Level.low == Level.high) = false := rfl

/-- Trusted through `reviewed.txt`, so it is folded instead of read. -/
def Reviewed (n : ℕ) : Prop := n ≤ 100

theorem reviewed_ten : Reviewed 10 := show 10 ≤ 100 by decide

end OrderSynonyms
