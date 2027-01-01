import YangEvenCuts.SubsetCentralUniform
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000

noncomputable def subsetRateMajor (h:ℝ):ℝ:=16*Real.exp 2*h*(1+5*h)+5*h
noncomputable def subsetSelectMajor (h:ℝ):ℝ:=2*Real.sqrt ((8/3)*h)+(8/3)*h
noncomputable def subsetAlignMajor (h:ℝ):ℝ:=
  2*(h+5*h+10*subsetSelectMajor h+subsetRateMajor h+
    2*h*(Real.sqrt (24*h)+subsetPerpConstant))
noncomputable def subsetShiftMajor (h:ℝ):ℝ:=
  2*(Real.sqrt (24*h)+Real.sqrt (subsetPerpConstant^2+1)*Real.sqrt (subsetAlignMajor h))
noncomputable def subsetReturnMajor (h:ℝ):ℝ:=
  Real.sqrt (2*(subsetSelectMajor h+136*subsetShiftMajor h))+16*subsetShiftMajor h

theorem subsetRateMajor_cont :Continuous subsetRateMajor:=by unfold subsetRateMajor; fun_prop
theorem subsetSelectMajor_cont :Continuous subsetSelectMajor:=by unfold subsetSelectMajor; fun_prop
theorem subsetAlignMajor_cont :Continuous subsetAlignMajor:=by
  unfold subsetAlignMajor
  simp only [subsetRateMajor,subsetSelectMajor]
  fun_prop
theorem subsetShiftMajor_cont :Continuous subsetShiftMajor:=by
  unfold subsetShiftMajor
  simp only [subsetAlignMajor,subsetRateMajor,subsetSelectMajor]
  fun_prop
theorem subsetReturnMajor_cont :Continuous subsetReturnMajor:=by
  unfold subsetReturnMajor
  simp only [subsetShiftMajor,subsetAlignMajor,subsetRateMajor,subsetSelectMajor]
  fun_prop

theorem subsetMajor_zero:subsetRateMajor 0=0 ∧ subsetAlignMajor 0=0 ∧ subsetReturnMajor 0=0:=by
  simp [subsetRateMajor,subsetAlignMajor,subsetSelectMajor,subsetReturnMajor,subsetShiftMajor]

theorem subsetMajor_positive (h:ℝ) (hh:0≤h):
    0≤subsetRateMajor h ∧ 0≤subsetSelectMajor h ∧ 0≤subsetAlignMajor h ∧ 0≤subsetShiftMajor h ∧ 0≤subsetReturnMajor h:=by
  simp only [subsetRateMajor,subsetSelectMajor,subsetAlignMajor,subsetShiftMajor,subsetReturnMajor,subsetPerpConstant]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem subsetMajor_cutoff (ε:ℝ) (hε:0<ε):
    ∃ h:ℝ,0<h ∧ h≤1 ∧ 8*Real.exp 2*h≤1/2 ∧ subsetRateMajor h≤1/2 ∧ subsetAlignMajor h≤3/4 ∧ subsetReturnMajor h≤ε:=by
  obtain ⟨δ1,hδ1,H1⟩:=Metric.continuousAt_iff.mp subsetRateMajor_cont.continuousAt (1/2) (by norm_num)
  obtain ⟨δ2,hδ2,H2⟩:=Metric.continuousAt_iff.mp subsetAlignMajor_cont.continuousAt (3/4) (by norm_num)
  obtain ⟨δ3,hδ3,H3⟩:=Metric.continuousAt_iff.mp subsetReturnMajor_cont.continuousAt ε hε
  let h:=min (1/(16*Real.exp 2)) (min 1 (min (δ1/2) (min (δ2/2) (δ3/2))))
  have hh:0<h:=by unfold h; positivity
  have h1:h≤1:=le_trans (min_le_right _ _) (min_le_left _ _)
  have h2:h≤1/(16*Real.exp 2):=min_le_left _ _
  have h3:h≤δ1/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4:h≤δ2/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h5:h≤δ3/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd1:dist h 0<δ1:=by rw [Real.dist_eq,sub_zero,abs_of_pos hh]; linarith
  have hd2:dist h 0<δ2:=by rw [Real.dist_eq,sub_zero,abs_of_pos hh]; linarith
  have hd3:dist h 0<δ3:=by rw [Real.dist_eq,sub_zero,abs_of_pos hh]; linarith
  have H1':=H1 hd1
  have H2':=H2 hd2
  have H3':=H3 hd3
  rw [subsetMajor_zero.1,Real.dist_eq,sub_zero] at H1'
  rw [subsetMajor_zero.2.1,Real.dist_eq,sub_zero] at H2'
  rw [subsetMajor_zero.2.2,Real.dist_eq,sub_zero] at H3'
  refine ⟨h,hh,h1,?_,(le_abs_self _).trans H1'.le,(le_abs_self _).trans H2'.le,(le_abs_self _).trans H3'.le⟩
  have H:=(le_div_iff₀ (show 0<16*Real.exp 2 by positivity)).mp h2
  nlinarith only [H]

end YangEvenCuts
