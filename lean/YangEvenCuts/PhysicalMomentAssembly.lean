import YangEvenCuts.HessianDiagonalization
import YangEvenCuts.GradeConcentrationMoments
import YangEvenCuts.JointConcentrationMoments

/-! Connect the direct-sum exponential product to the actual three
exterior-grade probability measures and the manuscript's common center. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertPMA (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPMA (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "H" => RealThreeSum X Y Z
local notation "I" => Fin (Module.finrank ℂ (PlaneFock n))

noncomputable def threeGramWeights (w:Form d 2) (x:X) (y:Y) (z:Z) : Fin 3→I→ℝ :=
  Fin.cases (gradeGramWeights w x) (Fin.cases (gradeGramWeights w y) (fun _ => gradeGramWeights w z))

noncomputable def threeGramRates (w:Form d 2) (R₁ R₂ R₃:ℝ) : Fin 3→I→ℝ :=
  Fin.cases (gramNormalizedRates w R₁) (Fin.cases (gramNormalizedRates w R₂) (fun _ => gramNormalizedRates w R₃))

noncomputable def physicalCenter (w:Form d 2) (R₁ R₂ R₃:ℝ) (x:X) (y:Y) (z:Z) : ℝ :=
    (⟪x,gradeGramD w R₁ x⟫_ℝ+⟪y,gradeGramD w R₂ y⟫_ℝ+⟪z,gradeGramD w R₃ z⟫_ℝ)/3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem threeGram_center (w:Form d 2) (R₁ R₂ R₃:ℝ) (x:X) (y:Y) (z:Z) :
    jointCenter (threeGramWeights w x y z) (threeGramRates w R₁ R₂ R₃)=physicalCenter w R₁ R₂ R₃ x y z := by
  unfold jointCenter physicalCenter
  rw [Fin.sum_univ_three]
  rw [gradeGram_mean,gradeGram_mean,gradeGram_mean]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem directGram_joint_exp (w:Form d 2) (R₁ R₂ R₃ u:ℝ) (x:X) (y:Y) (z:Z) :
    ‖directGramExp w R₁ R₂ R₃ (u/2) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖^2=
      (∑ j,expMoment (threeGramWeights w x y z j) (threeGramRates w R₁ R₂ R₃ j) u)/3 := by
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,
    inv_pow,Real.sq_sqrt (by norm_num : 0≤(3:ℝ)),directGramExp,blockDiag3_norm_sq]
  change (3:ℝ)⁻¹*(‖gradeGramExp w R₁ (u/2) x‖^2+‖gradeGramExp w R₂ (u/2) y‖^2+
    ‖gradeGramExp w R₃ (u/2) z‖^2)=_
  rw [gradeGram_expMoment,gradeGram_expMoment,gradeGram_expMoment,Fin.sum_univ_three]
  change (3:ℝ)⁻¹*(expMoment _ _ u+expMoment _ _ u+expMoment _ _ u)=
    (expMoment (gradeGramWeights w x) (gramNormalizedRates w R₁) u+
      expMoment (gradeGramWeights w y) (gramNormalizedRates w R₂) u+
      expMoment (gradeGramWeights w z) (gramNormalizedRates w R₃) u)/3
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem directGram_joint_moments (w:Form d 2) (R₁ R₂ R₃ u:ℝ) (hu:0<u)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (h:‖directGramExp w R₁ R₂ R₃ (u/2) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖*
       ‖directGramExp w R₁ R₂ R₃ (-(u/2)) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖≤2) (j:Fin 3) :
    let p := threeGramWeights w x y z j
    let q := fun i => threeGramRates w R₁ R₂ R₃ j i-physicalCenter w R₁ R₂ R₃ x y z
    (∑ i,p i*Real.exp (u*|q i|))≤24 ∧
    (∑ i,p i*(q i)^2)≤48/u^2 ∧
    (∑ i,p i*(q i)^4)≤576/u^4 := by
  let p := threeGramWeights w x y z
  let q := threeGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃
  have hp (j:Fin 3) (i:I) : 0≤p j i := by
    fin_cases j <;> exact gradeGramWeights_nonneg _ _ _
  have hn (j:Fin 3) : ∑ i,p j i=1 := by
    fin_cases j
    · exact gradeGramWeights_sum w x hx
    · exact gradeGramWeights_sum w y hy
    · exact gradeGramWeights_sum w z hz
  have hh := pow_le_pow_left₀ (by positivity : 0≤
    ‖directGramExp w R₁ R₂ R₃ (u/2) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖*
    ‖directGramExp w R₁ R₂ R₃ (-(u/2)) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖) h 2
  rw [mul_pow,show -(u/2)=(-u)/2 by ring,directGram_joint_exp,directGram_joint_exp] at hh
  norm_num at hh
  have h₁ := joint_absolute_exp p q hp hn u hu hh j
  have h₂ := joint_second_fourth p q hp hn u hu hh j
  have hm : jointCenter p q=physicalCenter w R₁ R₂ R₃ x y z := threeGram_center _ _ _ _ _ _ _
  rw [hm] at h₁ h₂
  exact ⟨h₁,h₂⟩

end
end YangEvenCuts
