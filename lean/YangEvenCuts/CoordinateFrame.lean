import YangEvenCuts.FlatAttainment

/-! The attaining two-form is the sum of the actual adjacent coordinate
basis wedges. This supplies the common-frame predicate for the lower-bound
witness in Theorem 1.1. -/
namespace YangEvenCuts
open scoped BigOperators

def singletonIndex {d : ℕ} (a : Fin d) : DetIndex d 1 :=
  ⟨{a}, Finset.card_singleton _⟩

theorem singletonIndex_injective (d : ℕ) : Function.Injective (singletonIndex (d := d)) := by
  intro a b h
  simpa [singletonIndex] using congrArg Subtype.val h

theorem singletonIndex_surjective (d : ℕ) : Function.Surjective (singletonIndex (d := d)) := by
  intro I
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp I.property
  exact ⟨a, Subtype.ext ha.symm⟩

noncomputable def singletonEquiv (d : ℕ) : Fin d ≃ DetIndex d 1 :=
  Equiv.ofBijective singletonIndex ⟨singletonIndex_injective d, singletonIndex_surjective d⟩

noncomputable def detBasis {d k : ℕ} (I : DetIndex d k) : Form d k :=
  fun J => if J=I then 1 else 0

theorem inner_detBasis {d k : ℕ} (I J : DetIndex d k) :
    inner (detBasis I) (detBasis J) = if I=J then 1 else 0 := by
  classical
  unfold inner detBasis
  rw [Finset.sum_eq_single I]
  · simp
  · intro a _ h
    simp [h]
  · simp

noncomputable def standardFrame (d : ℕ) : Frame d where
  vec a := detBasis (singletonIndex a)
  orthonormal := by
    intro i j
    rw [inner_detBasis]
    by_cases h : i=j
    · simp [h]
    · simp [h, show singletonIndex i ≠ singletonIndex j from fun he => h (singletonIndex_injective d he)]

theorem wedge_detBasis_coeff {d k l : ℕ} (I : DetIndex d k) (J : DetIndex d l)
    (K : DetIndex d (k+l)) :
    wedge (detBasis I) (detBasis J) K =
      if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then shuffleSign I.val J.val else 0 := by
  classical
  unfold wedge detBasis
  rw [Finset.sum_eq_single I]
  · rw [Finset.sum_eq_single J]
    · simp
    · intro b _ h
      simp [h]
    · simp
  · intro a _ h
    apply Finset.sum_eq_zero
    intro b _
    simp [h]
  · simp

theorem standard_pair_coeff {n : ℕ} (a : Fin n) (K : DetIndex (2*n) 2) :
    wedge ((standardFrame (2*n)).vec (evenCoord a))
      ((standardFrame (2*n)).vec (oddCoord a)) K =
        if pairIndex (singletonIndex a) = K then 1 else 0 := by
  change wedge (detBasis (singletonIndex (evenCoord a)))
    (detBasis (singletonIndex (oddCoord a))) K = _
  rw [wedge_detBasis_coeff]
  have hd : Disjoint ({evenCoord a} : Finset (Fin (2*n))) {oddCoord a} := by
    simp [even_ne_odd]
  have hp : (pairIndex (singletonIndex a)).val =
      ({evenCoord a} : Finset (Fin (2*n))) ∪ {oddCoord a} := by
    simp [pairIndex, pairCoords, singletonIndex]
  have hsign : shuffleSign ({evenCoord a} : Finset (Fin (2*n))) {oddCoord a} = 1 := by
    have hlt : evenCoord a < oddCoord a := by
      change 2*a.val < 2*a.val+1
      omega
    simp [shuffleSign, Finset.filter_singleton, not_lt_of_ge hlt.le]
  change (if Disjoint ({evenCoord a} : Finset (Fin (2*n))) {oddCoord a} ∧
      {evenCoord a} ∪ {oddCoord a} = K.val
      then shuffleSign {evenCoord a} {oddCoord a} else 0) = _
  rw [hsign]
  by_cases h : pairIndex (singletonIndex a) = K
  · rw [if_pos ⟨hd, hp.symm.trans (congrArg Subtype.val h)⟩, if_pos h]
  · rw [if_neg (fun he => h (Subtype.ext (hp.trans he.2))), if_neg h]

theorem flatTwoForm_standard (n : ℕ) :
    flatTwoForm (standardFrame (2*n)) = coordinatePair n := by
  classical
  funext K
  unfold flatTwoForm coordinatePair embedPaired
  calc
    (∑ a : Fin n, wedge ((standardFrame (2*n)).vec ⟨2*a.val, by omega⟩)
        ((standardFrame (2*n)).vec ⟨2*a.val+1, by omega⟩) K) =
      ∑ a : Fin n, if pairIndex (singletonIndex a) = K then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        exact standard_pair_coeff a K
    _ = ∑ I : DetIndex n 1, if pairIndex I = K then pairedConst n 1 1 I else 0 := by
      apply Fintype.sum_equiv (singletonEquiv n)
      intro a
      rfl

/-- The specific attaining triple can be chosen from a single standard
orthonormal frame, with all phases equal to one. -/
theorem flat_attainment_commonFrame (r s t : ℕ) :
    ∃ (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
      (z : Form (2*(r+s+t)) (2*t)),
      IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ ‖volume3 x y z‖^2 = yang r s t ∧
        CommonFrame x y z := by
  let n := r+s+t
  let x := embedPaired (flatPaired n r)
  let y := embedPaired (flatPaired n s)
  let z := embedPaired (flatPaired n t)
  refine ⟨x,y,z,embedded_flat_unit (by omega),
    embedded_flat_unit (by omega), embedded_flat_unit (by omega),?_,?_⟩
  · change ‖volume3 (embedPaired (flatPaired n r))
      (embedPaired (flatPaired n s)) (embedPaired (flatPaired n t))‖^2 = _
    unfold n
    rw [embedded_flat_volume]
    have hr : (0 : ℝ) < (r+s+t).choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ r+s+t)
    have hs : (0 : ℝ) < (r+s+t).choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ r+s+t)
    have ht : (0 : ℝ) < (r+s+t).choose t := by exact_mod_cast Nat.choose_pos (by omega : t ≤ r+s+t)
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hr.le, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
    rw [← flat_count_constant]
    field_simp
  · unfold CommonFrame
    refine ⟨standardFrame (2*n),1,1,1,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_,?_⟩
    · rw [flatTwoForm_standard]; exact coordinatePower_nonzero (by omega)
    · rw [flatTwoForm_standard]; exact coordinatePower_nonzero (by omega)
    · rw [flatTwoForm_standard]; exact coordinatePower_nonzero (by omega)
    · intro I; rw [flatTwoForm_standard, Q_coordinatePair (by omega), one_mul]
    · intro I; rw [flatTwoForm_standard, Q_coordinatePair (by omega), one_mul]
    · intro I; rw [flatTwoForm_standard, Q_coordinatePair (by omega), one_mul]

#print axioms standardFrame
#print axioms flatTwoForm_standard
#print axioms flat_attainment_commonFrame
end YangEvenCuts
