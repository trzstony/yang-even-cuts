import YangEvenCuts.PrimitiveBinomialModeBound
import YangEvenCuts.PrimitiveNormalized
import YangEvenCuts.PrimitiveRatioLowerExp

namespace YangEvenCuts
open scoped BigOperators

theorem normalizedSectorPurity_nonneg (f:Form d q) (j:ℕ) : 0≤normalizedSectorPurity f j := by
  unfold normalizedSectorPurity contractionSectorPurity
  split_ifs
  · apply div_nonneg _ (by positivity)
    unfold remainingPurity
    positivity
  · simp

theorem normalizedSectorPurity_endpoints (f:Form d q) (hf:normSq f=1) :
    normalizedSectorPurity f 0=1 ∧ normalizedSectorPurity f q=1 := by
  constructor
  · simp [normalizedSectorPurity,startingReturn_zeroSector,hf]
  · rw [normalizedSectorPurity,show contractionSectorPurity f q=contractionSectorPurity f 0 by simpa using (contractionSectorPurity_symm f 0 (Nat.zero_le _)).symm,startingReturn_zeroSector,hf]
    simp

theorem normalizedSectorPurity_mode_bound (f:Form d q) (hf:normSq f=1) (hqd:q≤d) (j:ℕ) (hj:j≤q) :
    normalizedSectorPurity f j≤12*Real.sqrt (1+(j:ℝ)) := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with he|hj0
  · subst j
    rw [(normalizedSectorPurity_endpoints f hf).1]
    norm_num
  rcases eq_or_lt_of_le hj with rfl|hjq
  · rw [(normalizedSectorPurity_endpoints f hf).2]
    have h:1≤Real.sqrt (1+(j:ℝ)):=by
      calc
        1=Real.sqrt 1:=Real.sqrt_one.symm
        _ ≤ _:=Real.sqrt_le_sqrt (by linarith [show 0≤(j:ℝ) by positivity])
    linarith
  let u:ℝ:=(j:ℝ)/q
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hu:0<u:=div_pos (by exact_mod_cast hj0) hq0
  have hu1:u<1:=(div_lt_one hq0).mpr (by exact_mod_cast hjq)
  have hmean:(q:ℝ)*u=j:=by dsimp [u]; field_simp
  have hmode:=primitiveBinomial_mode_lower q j hj u hu hu1 (by nlinarith [hmean]) (by nlinarith [hmean])
  rw [hmean] at hmode
  have hret:=startingReturn_le_norm hqd f u hu.le hu1.le
  rw [hf,one_pow] at hret
  have hsingle:primitiveBinomialMass q u j*normalizedSectorPurity f j≤startingReturn f u:=by
    rw [startingReturn_binomial]
    exact Finset.single_le_sum (fun k _=>mul_nonneg (primitiveBinomialMass_nonneg q u hu.le hu1.le k) (normalizedSectorPurity_nonneg f k)) (Finset.mem_range.mpr (by omega))
  have hd:0<12*Real.sqrt (1+(j:ℝ)):=by positivity
  have hh:= (mul_le_mul_of_nonneg_right hmode (normalizedSectorPurity_nonneg f j)).trans (hsingle.trans hret)
  rw [inv_mul_eq_div] at hh
  simpa only [one_mul] using (div_le_iff₀ hd).mp hh

end YangEvenCuts
