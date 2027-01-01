import YangEvenCuts.SubsetCentralUniform
namespace YangEvenCuts
noncomputable def subsetSelectError (ε δ:ℝ):ℝ:=2*Real.sqrt ((4/3)*(ε+δ))+(4/3)*(ε+δ)
noncomputable def subsetAlignError (n r:ℕ) (κ eps D:ℝ):ℝ:=
  2*(eps+5/Real.sqrt (r:ℝ)+10*D+subsetCentralRate r κ+
    (Real.sqrt (24*κ/(r:ℝ))+subsetPerpConstant)/Real.sqrt (particleR n r))
noncomputable def subsetShiftError (n r:ℕ) (κ μ:ℝ):ℝ:=
  (Real.sqrt (24*κ/(r:ℝ))+Real.sqrt (subsetPerpConstant^2+1)*Real.sqrt μ)/Real.sqrt (particleR n r)
noncomputable def subsetReturnError (n r:ℕ) (κ μ D:ℝ):ℝ:=
  Real.sqrt (2*(D+136*Real.sqrt (r:ℝ)*subsetShiftError n r κ μ))+16*Real.sqrt (r:ℝ)*subsetShiftError n r κ μ

end YangEvenCuts
