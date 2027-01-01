import YangEvenCuts.SubsetPolarUniform
import YangEvenCuts.SubsetGradeOperator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {n:ℕ}
attribute [local irreducible] twoFormLower transportP transportB gradeProject gradeEmbed

theorem subset_grade_P_fixed (w:Form (2*n) 2) (R:ℝ) (j:ℕ)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*j) x=x):
    gradeProject (2*n) (2*(j+1)) (transportP w R x)=transportP w R x:=by
  obtain ⟨a,ha⟩:=transport_grade_fixed_exists x hx
  rw [←ha]
  obtain ⟨z,hz⟩:=transport_raise_grade w R a
  let z':Form (2*n) (2*(j+1)):=regrade (by omega) z
  have H:gradeEmbed z'=gradeEmbed z:=gradeEmbed_regrade _ _
  rw [hz,←H,gradeProject_fix]

theorem subset_grade_Pstar_fixed (w:Form (2*n) 2) (R:ℝ) (j:ℕ)
    (y:PlaneFock n) (hy:gradeProject (2*n) (2*(j+1)) y=y):
    gradeProject (2*n) (2*j) (star (transportP w R) y)=star (transportP w R) y:=by
  obtain ⟨a,ha⟩:=transport_grade_fixed_exists y hy
  let a':Form (2*n) (2*j+2):=regrade (by omega) a
  have ha':gradeEmbed a'=y:=by rw [gradeEmbed_regrade,ha]
  rw [←ha']
  obtain ⟨z,hz⟩:=transport_lower_grade w R a'
  rw [hz,gradeProject_fix]

theorem subset_grade_polar_residual_caps (w:Form (2*n) 2) (hw:IsUnit w) (R:ℝ) (hR:0<R)
    (j:ℕ) (hj:j<n) (hκ:pairKappa n (j+1)≤4*R)
    (x y:PlaneFock n) (hx:gradeProject (2*n) (2*j) x=x) (hy:gradeProject (2*n) (2*(j+1)) y=y) (b:ℂ):
    let P:=transportP w R
    ‖star P (P x-b • y)‖≤2*‖P x-b • y‖ ∧
      ‖P (star P y-star b • x)‖≤2*‖star P y-star b • x‖:=by
  dsimp only
  let P:=transportP w R
  have hk:pairKappa n (j+1)≤(2:ℝ)^2*R:=by norm_num; exact hκ
  have hPx:=subset_grade_P_fixed w R j x hx
  have hPy:=subset_grade_Pstar_fixed w R j y hy
  have hg1:gradeProject (2*n) (2*(j+1)) (P x-b • y)=P x-b • y:=by
    rw [map_sub,map_smul]
    exact congrArg₂ (·-·) hPx (congrArg (fun z:PlaneFock n=>b • z) hy)
  have hg2:gradeProject (2*n) (2*j) (star P y-star b • x)=star P y-star b • x:=by
    rw [map_sub,map_smul]
    exact congrArg₂ (·-·) hPy (congrArg (fun z:PlaneFock n=>star b • z) hx)
  exact ⟨subset_grade_lower_cap w hw R 2 hR (by norm_num) (j+1) (by omega) (by omega) hk _ hg1,
    subset_grade_create_cap w hw R 2 hR (by norm_num) j hj hk _ hg2⟩

end YangEvenCuts
