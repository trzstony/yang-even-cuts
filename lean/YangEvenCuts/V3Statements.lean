import YangEvenCuts.Statements
namespace YangEvenCuts

/-- v3 Theorem 1.1: the threshold is absolute and no longer depends on a
quadratic-growth constant. This is the target proposition, not a premise. -/
def TripleYangV3Claim : Prop :=
  ∃ r₀ : ℕ, 1 ≤ r₀ ∧
    ∀ r s t : ℕ, r₀ ≤ r → r ≤ s → s ≤ t →
      (∀ (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
          (z : Form (2*(r+s+t)) (2*t)),
          IsUnit x → IsUnit y → IsUnit z →
          ‖volume3 x y z‖^2 ≤ yang r s t ∧
          (‖volume3 x y z‖^2 = yang r s t ↔ CommonFrame x y z)) ∧
      (∃ (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
          (z : Form (2*(r+s+t)) (2*t)),
          IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ ‖volume3 x y z‖^2 = yang r s t)

end YangEvenCuts
