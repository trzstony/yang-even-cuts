import YangEvenCuts.BandDDecay
import YangEvenCuts.GeometricBandSchur

/-! Global and blockwise [D,T] decay, with the polynomial band-distance
factor absorbed into half of the exponential rate. -/
namespace YangEvenCuts
open scoped BigOperators

theorem natDist_real (k j:ℕ) : (Nat.dist k j:ℝ)=|(k:ℝ)-(j:ℝ)| := by
  rcases le_total k j with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

noncomputable def commDecayRate := decayRate/2
noncomputable def commDecayConstant := 80*(commDecayRate⁻¹+2)+Real.exp commDecayRate

theorem commDecayRate_pos : 0<commDecayRate := by
  unfold commDecayRate
  exact div_pos decayRate_pos (by norm_num)

theorem commDecayConstant_pos : 0<commDecayConstant := by
  unfold commDecayConstant
  have h := commDecayRate_pos
  positivity

theorem absorb_linear_exp (c l:ℝ) (hc:0<c) (hl:0≤l) :
    (l+2)*Real.exp (-(2*c)*l)≤(c⁻¹+2)*Real.exp (-c*l) := by
  have h := Real.add_one_le_exp (c*l)
  have he : l≤c⁻¹*Real.exp (c*l) := by
    apply (le_inv_mul_iff₀ hc).mpr
    linarith
  have h2 : 2≤2*Real.exp (c*l) := by
    have hh := Real.exp_monotone (show 0≤c*l by positivity)
    rw [Real.exp_zero] at hh
    linarith
  have hs : l+2≤(c⁻¹+2)*Real.exp (c*l) := by nlinarith
  calc
    _ ≤ ((c⁻¹+2)*Real.exp (c*l))*Real.exp (-(2*c)*l) :=
      mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc,← Real.exp_add,show c*l+(-(2*c)*l)=-c*l by ring]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem bandD_comm_exp (A:EndOp E) (k j:ℕ) (hk:1≤k) (hj:1≤j)
    (hIter : ∀ v : List Bool, ∀ y:E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (u:Bool) (x:gramBand A (j:ℝ)) :
    ‖bandBlock A k j (opComm (gramD A) (alLetter A u)) x‖≤
      commDecayConstant*Real.exp (-commDecayRate*(Nat.dist k j:ℝ))*‖x‖ := by
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hJ (y:E) : ‖alJ A y‖≤‖y‖ := by simpa [alIter] using hIter [] y
  let l : ℝ := Nat.dist k j
  have hl : 0≤l := by positivity
  by_cases hnear : Nat.dist k j≤1
  · have h1 := bandD_comm_uniform A k j hk' hj' hJ u x
    have hl1 : l≤1 := by change (Nat.dist k j:ℝ)≤1; exact_mod_cast hnear
    have hExp : Real.exp (-commDecayRate)≤Real.exp (-commDecayRate*l) := by
      apply Real.exp_le_exp.mpr
      nlinarith [commDecayRate_pos]
    have hprod : 1≤commDecayConstant*Real.exp (-commDecayRate*l) := by
      calc
        1=Real.exp commDecayRate*Real.exp (-commDecayRate) := by rw [← Real.exp_add]; simp
        _ ≤ commDecayConstant*Real.exp (-commDecayRate*l) := by
          exact mul_le_mul (by unfold commDecayConstant; have h := inv_nonneg.mpr commDecayRate_pos.le; nlinarith) hExp (Real.exp_nonneg _) commDecayConstant_pos.le
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hprod (norm_nonneg x))
  · have hd : Nat.dist k j≥2 := by omega
    have hX : ∀ y:gramBand A (j:ℝ),
        ‖bandBlock A k j (alLetter A u) y‖≤80*Real.exp (-decayRate*l)*‖y‖ := by
      intro y
      rcases le_total k j with h|h
      · rw [Nat.dist_eq_sub_of_le h] at hd
        have hkj : k+2≤j := by omega
        have hl' : l=(j:ℝ)-(k:ℝ) := by dsimp [l]; rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
        rw [hl']; exact bandBlock_exp_lower A j k hk hkj hIter u y
      · rw [Nat.dist_eq_sub_of_le_right h] at hd
        have hjk : j+2≤k := by omega
        have hl' : l=(k:ℝ)-(j:ℝ) := by dsimp [l]; rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
        rw [hl']; exact bandBlock_exp_upper A j k hj hjk hIter u y
    have hh := bandD_comm_from_block A (alLetter A u) k j hk' hj' _ (by positivity) hX x
    rw [← natDist_real] at hh
    have hAbs := absorb_linear_exp commDecayRate l commDecayRate_pos hl
    have hc : 2*commDecayRate=decayRate := by unfold commDecayRate; ring
    rw [hc] at hAbs
    have hfinal : (l+2)*(80*Real.exp (-decayRate*l))≤commDecayConstant*Real.exp (-commDecayRate*l) := by
      calc
        _ = 80*((l+2)*Real.exp (-decayRate*l)) := by ring
        _ ≤ 80*((commDecayRate⁻¹+2)*Real.exp (-commDecayRate*l)) := mul_le_mul_of_nonneg_left hAbs (by norm_num)
        _ ≤ _ := by unfold commDecayConstant; nlinarith [mul_nonneg (Real.exp_nonneg commDecayRate) (Real.exp_nonneg (-commDecayRate*l))]
    exact hh.trans (mul_le_mul_of_nonneg_right hfinal (norm_nonneg _))

theorem D_comm_global (A:EndOp E)
    (hIter : ∀ v : List Bool, ∀ y:E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (u:Bool) (x:E) :
    ‖opComm (gramD A) (alLetter A u) x‖≤
      (2*commDecayConstant*(1-Real.exp (-commDecayRate))⁻¹)*‖x‖ := by
  apply band_exp_schur A _ _ _ commDecayConstant_pos.le commDecayRate_pos
  intro k j hk hj y
  exact bandD_comm_exp A k j (bandSupport_pos A k hk) (bandSupport_pos A j hj) hIter u y

#print axioms D_comm_global
end
end YangEvenCuts
