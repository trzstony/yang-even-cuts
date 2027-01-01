import Init.Omega

/-! Integer index domain for the exterior-power proof, v2 §§1, 3, 7.
All claims here are independent of analytic estimates. -/
namespace YangEvenCuts

/-- The smallest half-degree is at most one third of the ambient number
of planes; the middle half-degree is strictly below one half if r>0. -/
theorem orderedDegrees (r s t : Nat) (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t) :
    3*r ≤ r+s+t ∧ 2*s < r+s+t ∧ 0 < r+s ∧ 0 < s+t := by
  omega

/-- Each complementary half-degree is at least the smallest degree. -/
theorem complementDegrees (r s t : Nat) (hrs : r ≤ s) (hst : s ≤ t) :
    2*r ≤ s+t ∧ r ≤ r+t ∧ r ≤ r+s := by
  omega

/-- A single transfer between two slots preserves the ambient degree.
Used when §7.2 moves one factor across the volume. -/
theorem transferSum (i j k : Nat) (hk : 0 < k) :
    (i+1)+j+(k-1) = i+j+k := by
  omega

/-- Exact integer form of the three-sector matching identities, §10.2.
The inequalities are exactly the nonnegativity of the three counts. -/
theorem sectorMatching (j k l : Nat) (h₁ : j ≤ k+l) (h₂ : k ≤ j+l)
    (h₃ : l ≤ j+k) :
    (j+k-l)+(j+l-k) = 2*j ∧
    (j+k-l)+(k+l-j) = 2*k ∧
    (j+l-k)+(k+l-j) = 2*l := by
  omega

/-- The shifts used in the separated-size argument are admissible. -/
theorem separatedShift (r s t q : Nat) (h : r+2*q ≤ s) (hst : s ≤ t) :
    q ≤ s ∧ q ≤ t ∧ r+q ≤ s-q ∧ r+q ≤ t-q ∧ s ≤ 2*(s-q) := by
  omega

#print axioms orderedDegrees
#print axioms complementDegrees
#print axioms transferSum
#print axioms sectorMatching
#print axioms separatedShift

end YangEvenCuts
