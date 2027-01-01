import YangEvenCuts.Foundations

/-! Public mathematical specification, proved by sharp_yang_triple in
TripleYangTheorem.lean. These are definitions, not axioms or assumptions. -/
namespace YangEvenCuts

open scoped BigOperators

/-- Unit coordinate form in the orthonormal wedge Hilbert metric. -/
def IsUnit {d k : ℕ} (x : Form d k) : Prop := normSq x = 1

/-- The normalized exterior power, with the vanishing case defined by zero.
Nonvanishing is separately required whenever this is used in an equality case. -/
noncomputable def normForm {d k : ℕ} (x : Form d k) : Form d k :=
  fun I => ((Real.sqrt (normSq x))⁻¹ : ℝ) * x I

/-- An orthonormal family of d vectors in the d-dimensional degree-one space.
Surjectivity of its linear action is to be proved from the finite dimension. -/
structure Frame (d : ℕ) where
  vec : Fin d → Form d 1
  orthonormal : ∀ i j, inner (vec i) (vec j) = if i = j then 1 else 0

/-- Pair planes in a single unitary frame, indexed by Fin n. -/
noncomputable def flatTwoForm {n : ℕ} (e : Frame (2*n)) : Form (2*n) 2 :=
  fun I => ∑ a : Fin n, wedge
    (e.vec ⟨2*a.val, by omega⟩)
    (e.vec ⟨2*a.val+1, by omega⟩) I

/-- Transport across a proved equality of grades. -/
def regrade {d k l : ℕ} (h : k=l) (x : Form d k) : Form d l := h ▸ x

/-- Actual exterior powers of a two-form, not a postulated pairing identity. -/
noncomputable def twoPower {d : ℕ} (w : Form d 2) : (j : ℕ) → Form d (2*j)
  | 0 => fun _ => 1
  | j+1 => regrade (by omega) (wedge (twoPower w j) w)

noncomputable def Q {d : ℕ} (w : Form d 2) (j : ℕ) : Form d (2*j) :=
  normForm (twoPower w j)

/-- Coefficient of the chosen increasing unit volume. The top grade has
one determinant index; that fact follows from detIndex_card. -/
noncomputable def topCoefficient {d : ℕ} (x : Form d d) : ℂ :=
  ∑ I, x I

noncomputable def volume3 {r s t : ℕ}
    (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
    (z : Form (2*(r+s+t)) (2*t)) : ℂ :=
  topCoefficient (regrade (by omega) (wedge (wedge x y) z))

/-- The common-frame equality predicate includes nonvanishing normalized
powers and independent unit complex phases. -/
def CommonFrame {r s t : ℕ}
    (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
    (z : Form (2*(r+s+t)) (2*t)) : Prop :=
  ∃ e : Frame (2*(r+s+t)), ∃ ζ₁ ζ₂ ζ₃ : ℂ,
    ‖ζ₁‖ = 1 ∧ ‖ζ₂‖ = 1 ∧ ‖ζ₃‖ = 1 ∧
    normSq (twoPower (flatTwoForm e) r) > 0 ∧
    normSq (twoPower (flatTwoForm e) s) > 0 ∧
    normSq (twoPower (flatTwoForm e) t) > 0 ∧
    (∀ I, x I = ζ₁ * Q (flatTwoForm e) r I) ∧
    (∀ I, y I = ζ₂ * Q (flatTwoForm e) s I) ∧
    (∀ I, z I = ζ₃ * Q (flatTwoForm e) t I)

/-- The target of Theorem 1.1 for the triple volume. This is a definition
of the proposition subsequently proved in TripleYangTheorem.lean. The
two-input permutation theorem and physical corollary are proved separately. -/
def TripleYangClaim : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ r₀ : ℕ, 1 ≤ r₀ ∧
    ∀ r s t : ℕ, r₀ ≤ r → r ≤ s → s ≤ t → (s : ℝ) ≤ C₀ * (r : ℝ)^2 →
      (∀ (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
          (z : Form (2*(r+s+t)) (2*t)),
          IsUnit x → IsUnit y → IsUnit z →
          ‖volume3 x y z‖^2 ≤ yang r s t ∧
          (‖volume3 x y z‖^2 = yang r s t ↔ CommonFrame x y z)) ∧
      (∃ (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
          (z : Form (2*(r+s+t)) (2*t)),
          IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ ‖volume3 x y z‖^2 = yang r s t)

end YangEvenCuts
