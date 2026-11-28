import Fixture.Defs

namespace Fixture

theorem mathlibOnly (s : Finset ℕ) : s.card ≤ s.card + 1 := Nat.le_succ _

theorem usesIdentical (s : Finset ℕ) : MyCard s ≤ MyCard s + 1 := Nat.le_succ _

theorem usesNearCopy (s : Finset ℕ) : MyCard2 s ≤ MyCard2 s + 1 := Nat.le_succ _

theorem usesInstance (p q : Pt) : (p + q).x = p.x + q.x := rfl

theorem usesNice (n : ℕ) (h : Nice n) : Fixture.Prime n := h.1

theorem usesMutual : Ev 2 := .succ (.succ .zero)

theorem usesMutual' : Ev' 2 := .succ (.succ .zero)

theorem usesNotation (a b : ℕ) : (a ⊞ b) = a + b + 1 := rfl

theorem usesAuxNames (n : ℕ) : eq_foo n ∨ proof_bar n ∨ match_baz n ∨ _hidden n := by
  sorry

theorem usesSynonym (a b : Rev ℕ) : a ≤ b ∨ b ≤ a := by
  sorry

theorem usesBox (b : Box) : (b.map id + b).val = b.val + b.val := rfl

theorem usesPrivate' (n : ℕ) : usesPrivate n ∨ True := Or.inr trivial

theorem usesDeriving : (Color.red == Color.green) = false := rfl

theorem usesNsConcepts (f : ℕ → ℕ) : Ns.Injective f ∨ Ns.Monotone f ∨ True := Or.inr (Or.inr trivial)

theorem usesBoxNeg (b : Box) : (-b).val = b.val := rfl

end Fixture
