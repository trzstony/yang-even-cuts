import YangEvenCuts.SubsetGradeProjection
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetTwoPower_smul (v:Form (2*n) 2) (c:ℂ) (j:ℕ):
    twoPower (c • v) j=c^j • twoPower v j:=by
  induction j with
  | zero=>simp [twoPower]
  | succ j ih=>rw [twoPower,twoPower,ih,wedge_smul_left,wedge_smul_right,regrade_smul,regrade_smul,smul_smul,pow_succ]

theorem subsetExp_grade (v:Form (2*n) 2) (j:ℕ) (hj:j≤n):
    gradeProject (2*n) (2*j) (inverseExteriorExponential v)=
      ((j.factorial:ℂ)⁻¹) • gradeEmbed (twoPower v j):=by
  unfold inverseExteriorExponential
  exact subsetGradeProject_sum _ _ (fun k _=>by rw [map_smul,gradeProject_fix]) j (Finset.mem_range.mpr (by omega))

theorem subsetQ_norm_general (v:Form (2*n) 2) (j:ℕ) (hn:0<normSq (twoPower v j)):
    ‖gradeEmbed (Q v j)‖=1:=by
  have h:=normForm_unit (twoPower v j) hn
  change normSq (Q v j)=1 at h
  have he:=gradeEmbed_norm (Q v j)
  rw [h] at he
  exact le_antisymm (le_of_sq_le_sq (by nlinarith only [he]) zero_le_one)
    (le_of_sq_le_sq (by nlinarith only [he]) (norm_nonneg _))

theorem subset_normalizedPower_mul (v:Form (2*n) 2) (j:ℕ) (hn:0<normSq (twoPower v j)):
    (Real.sqrt (normSq (twoPower v j)):ℂ) • gradeEmbed (Q v j)=gradeEmbed (twoPower v j):=by
  rw [←gradeEmbed_smul]
  congr 1
  funext I
  unfold Q normForm
  simp only [Pi.smul_apply,smul_eq_mul]
  have h: (Real.sqrt (normSq (twoPower v j)):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  push_cast
  field_simp

noncomputable def subsetExpAmplitude (v:Form (2*n) 2) (T:ℝ) (j:ℕ):ℝ:=
    (T^j/(j.factorial:ℝ))*Real.sqrt (normSq (twoPower v j))/‖inverseExteriorExponential ((T:ℂ) • v)‖

theorem subsetExpAmplitude_nonneg (v:Form (2*n) 2) (T:ℝ) (hT:0≤T) (j:ℕ):
    0≤subsetExpAmplitude v T j:=by unfold subsetExpAmplitude; positivity

theorem subsetExp_normalized_grade (v:Form (2*n) 2) (T:ℝ) (j:ℕ) (hj:j≤n)
    (hn:0<normSq (twoPower v j)):
    gradeProject (2*n) (2*j) (((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹) • inverseExteriorExponential ((T:ℂ) • v))=
      (subsetExpAmplitude v T j:ℂ) • gradeEmbed (Q v j):=by
  rw [map_smul,subsetExp_grade _ j hj,subsetTwoPower_smul,gradeEmbed_smul,←subset_normalizedPower_mul v j hn]
  simp only [smul_smul]
  congr 1
  unfold subsetExpAmplitude
  push_cast
  ring

theorem subsetFrame_power_positive (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j):
    0<normSq (twoPower (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) j):=by
  rw [←gradeEmbed_norm,inverseFrame_twoPower_embed,frameExteriorMap_norm,gradeEmbed_norm,subset_power_normSq t ht j]
  exact mul_pos (sq_pos_of_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j)) he

end YangEvenCuts
