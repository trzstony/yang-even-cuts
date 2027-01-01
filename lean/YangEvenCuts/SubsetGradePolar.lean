import YangEvenCuts.SubsetGradePolarCaps
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {n:ℕ}
attribute [local irreducible] twoFormLower transportP transportB gradeProject gradeEmbed transportPolar
theorem subset_grade_polar (w:Form (2*n) 2) (hw:IsUnit w) (R:ℝ) (hR:0<R)
    (j:ℕ) (hj:j<n) (hκ:pairKappa n (j+1)≤4*R)
    (x y:PlaneFock n) (hx:gradeProject (2*n) (2*j) x=x) (hy:gradeProject (2*n) (2*(j+1)) y=y)
    (b:ℂ) (hb:1/4≤‖b‖) (hb2:‖b‖≤2) (e:ℝ) (he:0≤e)
    (h1:‖transportP w R x-b • y‖≤e) (h2:‖star (transportP w R) y-star b • x‖≤e):
    let P:=transportP w R
    ‖transportPolar P x-(b/(‖b‖:ℂ)) • y‖≤68*e ∧
      ‖star (transportPolar P) y-(star b/(‖b‖:ℂ)) • x‖≤68*e ∧
      ‖transportB w R y-((‖b‖^2:ℝ):ℂ) • y‖≤4*e:=by
  dsimp only
  let P:=transportP w R
  obtain ⟨h3,h4⟩:=subset_grade_polar_residual_caps w hw R hR j hj hκ x y hx hy b
  have H:=subset_polar_uniform P x y b hb hb2 e he h1 h2 h3 h4
  refine ⟨H.1,H.2.1,?_⟩
  unfold transportB
  exact H.2.2

end YangEvenCuts
