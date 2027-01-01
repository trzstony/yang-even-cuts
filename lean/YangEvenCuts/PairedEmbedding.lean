import YangEvenCuts.Foundations

/-! Embed the paired coordinate sector into the full determinant space
using the two explicitly indexed modes of each plane. -/
namespace YangEvenCuts

open scoped BigOperators

def evenCoord {n : ℕ} (i : Fin n) : Fin (2*n) :=
  ⟨2*i.val, by omega⟩

def oddCoord {n : ℕ} (i : Fin n) : Fin (2*n) :=
  ⟨2*i.val+1, by omega⟩

theorem evenCoord_injective (n : ℕ) : Function.Injective (evenCoord (n := n)) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  dsimp [evenCoord] at e
  omega

theorem oddCoord_injective (n : ℕ) : Function.Injective (oddCoord (n := n)) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  dsimp [oddCoord] at e
  omega

theorem even_ne_odd {n : ℕ} (i j : Fin n) : evenCoord i ≠ oddCoord j := by
  intro h
  have e := congrArg Fin.val h
  dsimp [evenCoord, oddCoord] at e
  omega

def pairCoords {n : ℕ} (I : Finset (Fin n)) : Finset (Fin (2*n)) :=
  I.image evenCoord ∪ I.image oddCoord

theorem even_mem_pairCoords {n : ℕ} {i : Fin n} {I : Finset (Fin n)} :
    evenCoord i ∈ pairCoords I ↔ i ∈ I := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
      exact (evenCoord_injective n eq) ▸ ha
    · obtain ⟨a, _, eq⟩ := Finset.mem_image.mp h
      exact False.elim ((even_ne_odd i a) eq.symm)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem odd_mem_pairCoords {n : ℕ} {i : Fin n} {I : Finset (Fin n)} :
    oddCoord i ∈ pairCoords I ↔ i ∈ I := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a, _, eq⟩ := Finset.mem_image.mp h
      exact False.elim ((even_ne_odd a i) eq)
    · obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
      exact (oddCoord_injective n eq) ▸ ha
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem pairCoords_injective (n : ℕ) : Function.Injective (pairCoords (n := n)) := by
  intro I J h
  ext i
  rw [← even_mem_pairCoords (I := I), h, even_mem_pairCoords]

theorem pairCoords_card {n : ℕ} (I : Finset (Fin n)) :
    (pairCoords I).card = 2*I.card := by
  unfold pairCoords
  have h : Disjoint (I.image evenCoord) (I.image oddCoord) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    exact even_ne_odd i j (hi.trans hj.symm)
  rw [Finset.card_union_of_disjoint h,
    Finset.card_image_of_injective _ (evenCoord_injective n),
    Finset.card_image_of_injective _ (oddCoord_injective n)]
  omega

theorem pairCoords_union {n : ℕ} (I J : Finset (Fin n)) :
    pairCoords (I ∪ J) = pairCoords I ∪ pairCoords J := by
  unfold pairCoords
  rw [Finset.image_union, Finset.image_union]
  ac_rfl

theorem pairCoords_disjoint {n : ℕ} (I J : Finset (Fin n)) :
    Disjoint (pairCoords I) (pairCoords J) ↔ Disjoint I J := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp h (even_mem_pairCoords.mpr hi) (even_mem_pairCoords.mpr hj)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with he | ho
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact Finset.disjoint_left.mp h hi (even_mem_pairCoords.mp hy)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
      exact Finset.disjoint_left.mp h hi (odd_mem_pairCoords.mp hy)

def pairIndex {n j : ℕ} (I : DetIndex n j) : DetIndex (2*n) (2*j) :=
  ⟨pairCoords I.val, by rw [pairCoords_card, I.property]⟩

theorem pairIndex_injective (n j : ℕ) : Function.Injective (pairIndex (n := n) (j := j)) := by
  intro I J h
  apply Subtype.ext
  exact pairCoords_injective n (congrArg Subtype.val h)

/-- Push the paired coefficients into full exterior coordinates by zero
extension. -/
noncomputable def embedPaired {n j : ℕ} (x : PairedForm n j) : Form (2*n) (2*j) :=
  fun K => ∑ I : DetIndex n j, if pairIndex I = K then x I else 0

theorem embedPaired_at {n j : ℕ} (x : PairedForm n j) (I : DetIndex n j) :
    embedPaired x (pairIndex I) = x I := by
  classical
  unfold embedPaired
  have h (J : DetIndex n j) : (pairIndex J = pairIndex I) ↔ J = I :=
    ⟨fun he => pairIndex_injective n j he, fun he => congrArg pairIndex he⟩
  simp [h]

theorem embedPaired_zero {n j : ℕ} (x : PairedForm n j) (K : DetIndex (2*n) (2*j))
    (h : ∀ I : DetIndex n j, pairIndex I ≠ K) :
    embedPaired x K = 0 := by
  classical
  simp [embedPaired, h]

/-- The zero extension has exactly the coordinate Hilbert norm of the
paired form. -/
theorem embedPaired_normSq {n j : ℕ} (x : PairedForm n j) :
    normSq (embedPaired x) = normSq x := by
  classical
  unfold normSq
  let im := (Finset.univ : Finset (DetIndex n j)).image pairIndex
  calc
    (∑ K : DetIndex (2*n) (2*j), ‖embedPaired x K‖ ^ 2) =
        ∑ K ∈ im, ‖embedPaired x K‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro K _ hn
      have h : ∀ I : DetIndex n j, pairIndex I ≠ K := by
        intro I he
        apply hn
        exact Finset.mem_image.mpr ⟨I, Finset.mem_univ _, he⟩
      simp [embedPaired_zero x K h]
    _ = ∑ I : DetIndex n j, ‖embedPaired x (pairIndex I)‖ ^ 2 := by
      apply Finset.sum_image
      intro I _ J _ h
      exact pairIndex_injective n j h
    _ = ∑ I : DetIndex n j, ‖x I‖ ^ 2 := by
      simp only [embedPaired_at]

theorem embedded_flat_unit {n j : ℕ} (hj : j ≤ n) :
    normSq (embedPaired (flatPaired n j)) = 1 := by
  rw [embedPaired_normSq, flatPaired_unit hj]

#print axioms pairCoords_card
#print axioms pairCoords_disjoint
#print axioms pairIndex_injective
#print axioms embedPaired_at
#print axioms embedPaired_zero
#print axioms embedPaired_normSq
#print axioms embedded_flat_unit

end YangEvenCuts
