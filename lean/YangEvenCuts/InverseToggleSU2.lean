import YangEvenCuts.InverseOddPlane
namespace YangEvenCuts
open scoped BigOperators
local notation "V" => Reused.Fk (Fin 2)
local notation "e₀" => (fockDelta (∅:Finset (Fin 2)))
local notation "e₁" => (fockDelta ({0}:Finset (Fin 2)))
local notation "e₂" => (fockDelta ({1}:Finset (Fin 2)))
local notation "e₁₂" => (fockDelta ({0,1}:Finset (Fin 2)))

/-- Product of two unit-vector toggles in the plane spanned by the vectors. -/
noncomputable def inverseTwoToggle (z:ℂ) (b:ℝ):EndOp V:=
  majoranaPlus Reused.ann (0:Fin 2)*
    (z • Reused.cre (0:Fin 2)+star z • Reused.ann (0:Fin 2)+(b:ℂ) • majoranaPlus Reused.ann (1:Fin 2))

private theorem toggle0_vac : majoranaPlus Reused.ann (0:Fin 2) e₀=e₁:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  simp [Reused.sg]

private theorem toggle0_one : majoranaPlus Reused.ann (0:Fin 2) e₁=e₀:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  simp [Reused.sg]

private theorem toggle0_two : majoranaPlus Reused.ann (0:Fin 2) e₂=e₁₂:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  norm_num [Reused.sg]

private theorem toggle0_full : majoranaPlus Reused.ann (0:Fin 2) e₁₂=e₂:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  norm_num [Reused.sg]

private theorem toggle1_vac : majoranaPlus Reused.ann (1:Fin 2) e₀=e₂:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  simp [Reused.sg]

private theorem toggle1_one : majoranaPlus Reused.ann (1:Fin 2) e₁= -e₁₂:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  norm_num [Reused.sg,Finset.pair_comm]
  have H:({0}:Finset (Fin 2)).filter (·=0)={0}:=by decide
  rw [H]; simp

private theorem toggle1_two : majoranaPlus Reused.ann (1:Fin 2) e₂=e₀:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  simp [Reused.sg]

private theorem toggle1_full : majoranaPlus Reused.ann (1:Fin 2) e₁₂= -e₁:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,Reused.star_ann,fockDelta_cre,fockDelta_ann]
  norm_num [Reused.sg]
  have H:({0,1}:Finset (Fin 2)).erase 1={0}:=by decide
  rw [H]
  have H2:({0}:Finset (Fin 2)).filter (·=0)={0}:=by decide
  rw [H2]; simp

theorem inverseTwoToggle_vac (z:ℂ) (b:ℝ):
    inverseTwoToggle z b e₀=z • e₀+(b:ℂ) • e₁₂:=by
  unfold inverseTwoToggle
  rw [mul_apply_eq_comp]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,fockDelta_cre,fockDelta_ann,Finset.notMem_empty,ite_false,Reused.sg,
    Finset.filter_empty,Finset.card_empty,pow_zero,Finset.insert_empty,one_smul,smul_zero,add_zero,
    toggle1_vac,map_add,map_smul,toggle0_one,toggle0_two]

theorem inverseTwoToggle_full (z:ℂ) (b:ℝ):
    inverseTwoToggle z b e₁₂= -(b:ℂ) • e₀+star z • e₁₂:=by
  unfold inverseTwoToggle
  rw [mul_apply_eq_comp]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,fockDelta_cre,fockDelta_ann,toggle1_full]
  norm_num [Reused.sg,map_add,map_smul,toggle0_one,toggle0_two]
  abel

theorem inverseTwoToggle_one (z:ℂ) (b:ℝ):
    inverseTwoToggle z b e₁=star z • e₁-(b:ℂ) • e₂:=by
  unfold inverseTwoToggle
  rw [mul_apply_eq_comp]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,fockDelta_cre,fockDelta_ann,toggle1_one]
  norm_num [Reused.sg,map_add,map_smul,toggle0_vac,toggle0_full]
  module

theorem inverseTwoToggle_two (z:ℂ) (b:ℝ):
    inverseTwoToggle z b e₂=(b:ℂ) • e₁+z • e₂:=by
  unfold inverseTwoToggle
  rw [mul_apply_eq_comp]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,fockDelta_cre,fockDelta_ann,toggle1_two]
  norm_num [Reused.sg,map_add,map_smul,toggle0_vac,toggle0_full]
  abel

noncomputable def inverseToggleEvenMatrix (z:ℂ) (b:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  !![z,-(b:ℂ);(b:ℂ),star z]

noncomputable def inverseToggleOddMatrix (z:ℂ) (b:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  !![star z,(b:ℂ);-(b:ℂ),z]

theorem inverseToggle_matrices_SU2 (z:ℂ) (b:ℝ) (h:‖z‖^2+b^2=1):
    (inverseToggleEvenMatrix z b).conjTranspose*inverseToggleEvenMatrix z b=1∧
    (inverseToggleOddMatrix z b).conjTranspose*inverseToggleOddMatrix z b=1∧
    (inverseToggleEvenMatrix z b).det=1∧(inverseToggleOddMatrix z b).det=1:=by
  have hc:z*star z+(b:ℂ)^2=1:=by
    rw [Complex.star_def,Complex.mul_conj']
    exact_mod_cast h
  have hc':star z*z+(b:ℂ)^2=1:=by rw [mul_comm (star z) z]; exact hc
  change z*(starRingEnd ℂ) z+(b:ℂ)^2=1 at hc
  change (starRingEnd ℂ) z*z+(b:ℂ)^2=1 at hc'
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inverseToggleEvenMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.conj_ofReal] <;>
      first | linear_combination hc | linear_combination hc' | ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inverseToggleOddMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.conj_ofReal] <;>
      first | linear_combination hc | linear_combination hc' | ring
  · rw [Matrix.det_fin_two]
    simp [inverseToggleEvenMatrix]
    linear_combination hc
  · rw [Matrix.det_fin_two]
    simp [inverseToggleOddMatrix]
    linear_combination hc'

end YangEvenCuts
