import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs

namespace Fixture

/-- A helper lemma used only inside a proof term. -/
theorem helperLemma (n : ℕ) : 0 ≤ n := Nat.zero_le n

/-- A subtype value whose proof component mentions `helperLemma`. -/
def zeroBelow (n : ℕ) : {k : ℕ // k ≤ n} := ⟨0, helperLemma n⟩

/-- A point in the plane. -/
structure Pt where
  x : ℤ
  y : ℤ

/-- Componentwise addition. -/
instance : Add Pt := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩

/-- Exact structural copy of `Finset.card` under another name. -/
def MyCard {α : Type*} (s : Finset α) : ℕ := Multiset.card s.1

/-- Differs from `Finset.card` by one token. -/
def MyCard2 {α : Type*} (s : Finset α) : ℕ := Multiset.card s.1 + 0

/-- Same last name as Mathlib's `Nat.Prime`, different definition. -/
def Prime (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

mutual
inductive Ev : ℕ → Prop
  | zero : Ev 0
  | succ : Od n → Ev (n + 1)
inductive Od : ℕ → Prop
  | succ : Ev n → Od (n + 1)
end

mutual
inductive Ev' : ℕ → Prop
  | zero : Ev' 0
  | succ : Od' n → Ev' (n + 1)
inductive Od' : ℕ → Prop
  | succ : Ev' n → Od' (n + 1)
end

/-- A custom notation. -/
notation:65 a " ⊞ " b => a + b + 1

/-- Uses `Prime` (clash) and `zeroBelow` (proof-irrelevance check). -/
def Nice (n : ℕ) : Prop := Prime n ∧ (zeroBelow n).1 = 0

/-! ### Regression fixtures for defects found on real projects -/

/-- User definitions whose names look like compiler auxiliaries (must stay visible). -/
def eq_foo (n : ℕ) : Prop := n = 3
def proof_bar (n : ℕ) : Prop := n = 4
def match_baz (n : ℕ) : Prop := n = 5
def _hidden (n : ℕ) : Prop := n = 6

/-- A type synonym carrying its own order: structurally equal to `Id`, but must not fold. -/
def Rev (α : Type u) := α
instance (α : Type u) [LE α] : LE (Rev α) := ⟨fun a b => @LE.le α _ b a⟩

/-- Unrelated name sharing a last component with many library declarations. -/
structure Box where
  val : ℕ
def Box.map (f : ℕ → ℕ) (b : Box) : Box := ⟨f b.val⟩
instance Box.instAdd : Add Box := ⟨fun a b => ⟨a.val + b.val⟩⟩

/-- Private helper. -/
private def hiddenImpl (n : ℕ) : Prop := n = 7
def usesPrivate (n : ℕ) : Prop := hiddenImpl n

/-- Derived instances. -/
inductive Color | red | green
  deriving DecidableEq

/-- Redefines root/one-namespace Mathlib concepts under an unrelated namespace (must be flagged). -/
def Ns.Injective (f : ℕ → ℕ) : Prop := ∀ a b, f a = f b → a = b ∨ a = b
def Ns.Monotone (f : ℕ → ℕ) : Prop := ∀ a b, a ≤ b → f a ≤ f b ∨ True

/-- Implements a structure field under the field's name (must not be flagged against `Neg.neg`). -/
def Box.neg (b : Box) : Box := ⟨b.val⟩
instance : Neg Box := ⟨Box.neg⟩

end Fixture
