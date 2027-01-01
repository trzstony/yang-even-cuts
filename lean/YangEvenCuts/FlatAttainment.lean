import YangEvenCuts.PairedPowers

/-! Exact attained lower bound in the full coordinate exterior model, §1.
The canonical paired powers are normalized without any asymptotic assumption. -/
namespace YangEvenCuts
open scoped BigOperators

theorem normSq_pairedConst (n j : ℕ) (a : ℂ) :
    normSq (pairedConst n j a) = (n.choose j : ℝ) * ‖a‖^2 := by
  simp [normSq, pairedConst, detIndex_card]

theorem coordinatePower_normSq (n j : ℕ) :
    normSq (twoPower (coordinatePair n) j) =
      (n.choose j : ℝ) * (j.factorial : ℝ)^2 := by
  rw [twoPower_coordinatePair, embedPaired_normSq, normSq_pairedConst]
  norm_cast

theorem coordinatePower_nonzero {n j : ℕ} (hj : j ≤ n) :
    0 < normSq (twoPower (coordinatePair n) j) := by
  rw [coordinatePower_normSq]
  have : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  positivity

/-- Normalization of the actual exterior power equals the unit flat paired
coefficient vector, not merely an abstractly normalized model. -/
theorem Q_coordinatePair {n j : ℕ} (hj : j ≤ n) :
    Q (coordinatePair n) j = embedPaired (flatPaired n j) := by
  classical
  have hf : (0 : ℝ) < j.factorial := by positivity
  have hc : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hs : Real.sqrt (n.choose j : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hc)
  unfold Q normForm
  rw [coordinatePower_normSq, Real.sqrt_mul hc.le, Real.sqrt_sq hf.le,
    twoPower_coordinatePair]
  funext K
  by_cases h : ∃ I : DetIndex n j, pairIndex I = K
  · obtain ⟨I, rfl⟩ := h
    rw [embedPaired_at, embedPaired_at]
    simp only [pairedConst, flatPaired]
    push_cast
    have hf' : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
    have hs' : (Real.sqrt (n.choose j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp
  · have hh : ∀ I : DetIndex n j, pairIndex I ≠ K := fun I he => h ⟨I,he⟩
    rw [embedPaired_zero _ _ hh, embedPaired_zero _ _ hh, mul_zero]

theorem Q_coordinatePair_unit {n j : ℕ} (hj : j ≤ n) :
    IsUnit (Q (coordinatePair n) j) := by
  rw [Q_coordinatePair hj]
  exact embedded_flat_unit hj

theorem regrade_trans {d k l m : ℕ} (h : k=l) (e : l=m) (x : Form d k) :
    regrade e (regrade h x) = regrade (h.trans e) x := by
  subst l
  subst m
  rfl

theorem wedge_regrade_left {d k k' l : ℕ} (h : k=k')
    (x : Form d k) (y : Form d l) :
    wedge (regrade h x) y = regrade (congrArg (·+l) h) (wedge x y) := by
  subst k'
  rfl

theorem volume3_embedded {r s t : ℕ} (x : PairedForm (r+s+t) r)
    (y : PairedForm (r+s+t) s) (z : PairedForm (r+s+t) t) :
    volume3 (embedPaired x) (embedPaired y) (embedPaired z) =
      topCoefficient (embedPaired (pairedMul (pairedMul x y) z)) := by
  unfold volume3
  congr 1
  rw [← wedge_embedded (pairedMul x y) z, ← wedge_embedded x y,
    wedge_regrade_left, regrade_trans]

/-- The top exterior determinant coefficient of the embedded constant is
the same constant, because the top degree has exactly one determinant. -/
theorem topCoefficient_const (n : ℕ) (a : ℂ) :
    topCoefficient (embedPaired (pairedConst n n a)) = a := by
  classical
  let I : DetIndex n n := ⟨Finset.univ, by simp⟩
  have hfull (K : DetIndex (2*n) (2*n)) : K = pairIndex I := by
    apply Subtype.ext
    have h₁ : K.val = Finset.univ := Finset.eq_univ_of_card K.val (by simpa using K.property)
    have h₂ : (pairIndex I).val = Finset.univ :=
      Finset.eq_univ_of_card (pairIndex I).val (by simpa using (pairIndex I).property)
    exact h₁.trans h₂.symm
  unfold topCoefficient
  rw [Finset.sum_eq_single (pairIndex I)]
  · exact embedPaired_at (pairedConst n n a) I
  · intro K _ h
    exact False.elim (h (hfull K))
  · simp

theorem embedded_flat_volume (r s t : ℕ) :
    volume3 (embedPaired (flatPaired (r+s+t) r))
      (embedPaired (flatPaired (r+s+t) s))
      (embedPaired (flatPaired (r+s+t) t)) =
    (partitionCount r s t : ℂ) *
      (((Real.sqrt ((r+s+t).choose r : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((r+s+t).choose s : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((r+s+t).choose t : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [volume3_embedded]
  change topCoefficient (embedPaired (pairedMul (pairedMul
    (pairedConst _ _ _) (pairedConst _ _ _)) (pairedConst _ _ _))) = _
  rw [pairedMul_const_eq, pairedMul_const_eq, topCoefficient_const, partitionCount_eq]
  have hcount : (r+s).choose r * (r+s+t).choose (r+s) =
      (r+s+t).choose r * (s+t).choose s := by
    rw [Nat.mul_comm ((r+s).choose r), Nat.choose_mul (by omega : r ≤ r+s)]
    rw [show r+s+t-r=s+t by omega, show r+s-r=s by omega]
  push_cast
  have hh : ((r+s).choose r : ℂ)*((r+s+t).choose (r+s) : ℂ) =
      ((r+s+t).choose r : ℂ)*((s+t).choose s : ℂ) := by exact_mod_cast hcount
  rw [← hh]
  ring

/-- A unit triple actually realizes the Yang value in the exterior model,
for every nonnegative triple of half-degrees, including the boundary. -/
theorem flat_attainment (r s t : ℕ) :
    ∃ (x : Form (2*(r+s+t)) (2*r)) (y : Form (2*(r+s+t)) (2*s))
      (z : Form (2*(r+s+t)) (2*t)),
      IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ ‖volume3 x y z‖^2 = yang r s t := by
  refine ⟨embedPaired (flatPaired _ r), embedPaired (flatPaired _ s),
    embedPaired (flatPaired _ t), embedded_flat_unit (by omega),
    embedded_flat_unit (by omega), embedded_flat_unit (by omega), ?_⟩
  rw [embedded_flat_volume]
  have hr : (0 : ℝ) < (r+s+t).choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ r+s+t)
  have hs : (0 : ℝ) < (r+s+t).choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ r+s+t)
  have ht : (0 : ℝ) < (r+s+t).choose t := by exact_mod_cast Nat.choose_pos (by omega : t ≤ r+s+t)
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt hr.le, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  rw [← flat_count_constant]
  field_simp
  <;> ring

#print axioms flat_attainment
#print axioms Q_coordinatePair
#print axioms coordinatePower_nonzero
end YangEvenCuts
