import YangEvenCuts.FrameExteriorForms

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

theorem frameExteriorMap_surjective (e:Frame (2*n)) : Function.Surjective (frameExteriorMap e) := by
  apply (LinearMap.injective_iff_surjective (f:=frameExteriorMap e)).mp
  intro x y h
  have hh:‖frameExteriorMap e (x-y)‖=0:=by rw [map_sub,h,sub_self,norm_zero]
  rw [frameExteriorMap_norm,norm_eq_zero,sub_eq_zero] at hh
  exact hh

theorem frameExteriorMap_ann (e:Frame (2*n)) (i:Fin (2*n)) (x:PlaneFock n) :
    frameExteriorMap e (Reused.ann i x)=frameAnn e i (frameExteriorMap e x) := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y,rfl⟩:=frameExteriorMap_surjective e z
  rw [frameExteriorMap_inner]
  calc
    Inner.inner ℂ (Reused.ann i x) y=Inner.inner ℂ x (Reused.cre i y):=by
      rw [←Reused.star_ann,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    _ = Inner.inner ℂ (frameExteriorMap e x) (frameExteriorMap e (Reused.cre i y)):=
      (frameExteriorMap_inner e _ _).symm
    _ = _ := by rw [frameExteriorMap_cre,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]

end
end YangEvenCuts
