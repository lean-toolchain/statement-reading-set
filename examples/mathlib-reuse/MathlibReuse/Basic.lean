import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs

/-!
Copies of Mathlib definitions. Exact copies are folded and a replacement is suggested;
a copy that differs by one token is read; a same-named but different definition is flagged.
-/

namespace MathlibReuse

/-- Exact copy of `Finset.card`. -/
def size {α : Type*} (s : Finset α) : ℕ := Multiset.card s.1

/-- Exact copy of `Function.comp`. -/
def compose {α β γ : Sort*} (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)

/-- Almost `Finset.card`: off by one token. -/
def sizePlus {α : Type*} (s : Finset α) : ℕ := Multiset.card s.1 + 0

/-- Same last name as `Nat.Prime`, different definition. -/
def Prime (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem size_le (s : Finset ℕ) : size s ≤ size s + 1 := Nat.le_succ _

theorem compose_apply (f g : ℕ → ℕ) : compose f g 0 = f (g 0) := rfl

theorem sizePlus_le (s : Finset ℕ) : sizePlus s ≤ sizePlus s + 1 := Nat.le_succ _

theorem prime_two : Prime 2 := by
  sorry

theorem card_le (s : Finset ℕ) : s.card ≤ s.card + 1 := Nat.le_succ _

end MathlibReuse
