import YangEvenCuts.PairSigns
import YangEvenCuts.Statements

/-! Actual exterior multiplication on the paired sector. The coordinate
signs, image restrictions, disjointness and grade transports are explicit. -/
namespace YangEvenCuts
open scoped BigOperators

theorem regrade_apply {d k l : ℕ} (h : k=l) (x : Form d k) (K : DetIndex d l) :
    regrade h x K = x ⟨K.val, K.property.trans h.symm⟩ := by
  subst l
  rfl

/-- Finite sum over the embedded paired sector; the coefficient may depend
arbitrarily on the full determinant coordinates. -/
theorem sum_embedPaired_mul {n j : ℕ} (x : PairedForm n j)
    (a : DetIndex (2*n) (2*j) → ℂ) :
    (∑ K, a K * embedPaired x K) = ∑ I, a (pairIndex I) * x I := by
  classical
  let im := (Finset.univ : Finset (DetIndex n j)).image pairIndex
  calc
    (∑ K, a K * embedPaired x K) =
        ∑ K ∈ im, a K * embedPaired x K := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro K _ hn
      have h : ∀ I : DetIndex n j, pairIndex I ≠ K := by
        intro I he
        exact hn (Finset.mem_image.mpr ⟨I, Finset.mem_univ _, he⟩)
      simp [embedPaired_zero x K h]
    _ = ∑ I : DetIndex n j, a (pairIndex I) * embedPaired x (pairIndex I) := by
      apply Finset.sum_image
      intro I _ J _ h
      exact pairIndex_injective n j h
    _ = ∑ I : DetIndex n j, a (pairIndex I) * x I := by
      simp only [embedPaired_at]

noncomputable def pairedMul {n i j : ℕ} (x : PairedForm n i) (y : PairedForm n j) :
    PairedForm n (i+j) :=
  fun K => ∑ I : DetIndex n i, ∑ J : DetIndex n j,
    if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then x I * y J else 0

/-- Restrict the two full exterior sums independently to the paired coordinate
images and remove the exact shuffle sign on disjoint pairs. -/
theorem wedge_embedded_coeff {n i j : ℕ} (x : PairedForm n i) (y : PairedForm n j)
    (K : DetIndex (2*n) (2*i+2*j)) :
    wedge (embedPaired x) (embedPaired y) K =
      ∑ I : DetIndex n i, ∑ J : DetIndex n j,
        if Disjoint I.val J.val ∧ pairCoords (I.val ∪ J.val) = K.val
        then x I * y J else 0 := by
  classical
  let a (I : DetIndex (2*n) (2*i)) (J : DetIndex (2*n) (2*j)) : ℂ :=
    if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val
    then shuffleSign I.val J.val else 0
  have ha : wedge (embedPaired x) (embedPaired y) K =
      ∑ I : DetIndex (2*n) (2*i), (∑ J : DetIndex (2*n) (2*j),
        a I J * embedPaired y J) * embedPaired x I := by
    unfold wedge
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J _
    dsimp [a]
    split <;> simp_all <;> ring
  rw [ha, sum_embedPaired_mul]
  apply Finset.sum_congr rfl
  intro I _
  rw [sum_embedPaired_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J _
  have he : Disjoint (pairIndex I).val (pairIndex J).val ∧
      (pairIndex I).val ∪ (pairIndex J).val = K.val ↔
      Disjoint I.val J.val ∧ pairCoords (I.val ∪ J.val) = K.val := by
    simp only [pairIndex, pairCoords_disjoint, pairCoords_union]
  dsimp [a]
  by_cases h : Disjoint I.val J.val ∧ pairCoords (I.val ∪ J.val) = K.val
  · rw [if_pos (he.mpr h), if_pos h]
    change shuffleSign (pairCoords I.val) (pairCoords J.val) * y J * x I = x I * y J
    rw [pair_shuffleSign _ _ h.1]
    ring
  · rw [if_neg (fun e => h (he.mp e)), if_neg h]
    simp

theorem wedge_embedded_at {n i j : ℕ} (x : PairedForm n i) (y : PairedForm n j)
    (L : DetIndex n (i+j)) :
    regrade (by omega : 2*i+2*j=2*(i+j))
      (wedge (embedPaired x) (embedPaired y)) (pairIndex L) = pairedMul x y L := by
  rw [regrade_apply, wedge_embedded_coeff]
  unfold pairedMul
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  have he : pairCoords (I.val ∪ J.val) = (pairIndex L).val ↔
      I.val ∪ J.val = L.val := by
    exact ⟨fun h => pairCoords_injective n h, congrArg pairCoords⟩
  simp only [he]

theorem wedge_embedded {n i j : ℕ} (x : PairedForm n i) (y : PairedForm n j) :
    regrade (by omega : 2*i+2*j=2*(i+j)) (wedge (embedPaired x) (embedPaired y)) =
      embedPaired (pairedMul x y) := by
  classical
  funext K
  by_cases h : ∃ L : DetIndex n (i+j), pairIndex L = K
  · obtain ⟨L, rfl⟩ := h
    rw [embedPaired_at, wedge_embedded_at]
  · rw [embedPaired_zero _ _ (fun L hL => h ⟨L,hL⟩), regrade_apply, wedge_embedded_coeff]
    apply Finset.sum_eq_zero
    intro I _
    apply Finset.sum_eq_zero
    intro J _
    split
    · rename_i hij
      exfalso
      have hc : (I.val ∪ J.val).card = i+j := by
        rw [Finset.card_union_of_disjoint hij.1, I.property, J.property]
      exact h ⟨⟨I.val ∪ J.val, hc⟩, Subtype.ext hij.2⟩
    · rfl

#print axioms wedge_embedded
#print axioms wedge_embedded_coeff
end YangEvenCuts
