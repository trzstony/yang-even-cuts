import YangEvenCuts.InversePlanePolynomial
import YangEvenCuts.InversePlaneAction
import YangEvenCuts.InverseRotationCre
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inversePhaseCreator_sq (i j:Fin d) (ζ:ℂ):
    (ζ • inversePairCreator i j)*(ζ • inversePairCreator i j)=0:=by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,inversePairCreator_sq,smul_zero]

theorem inversePhaseCreator_triple (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1):
    (ζ • inversePairCreator i j)*star (ζ • inversePairCreator i j)*(ζ • inversePairCreator i j)=ζ • inversePairCreator i j:=by
  have hz:ζ*star ζ=1:=by rw [Complex.star_def,Complex.mul_conj',hζ]; norm_num
  simp only [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,inversePairCreator_triple i j hij]
  congr 1
  calc
    _=ζ*ζ*star ζ:=by ring
    _=ζ:=by rw [mul_assoc,hz,mul_one]

theorem inverse_cre_anti (i j:Fin d):Reused.cre i*Reused.cre j= -(Reused.cre j*Reused.cre i):=by
  have h:=congrArg star (car_anti_neg Reused.ann Reused.car_ann j i)
  simpa only [star_mul,star_neg,Reused.star_ann] using h

theorem inverse_cre_ann_anti (i j:Fin d) (hij:i≠j):
    Reused.cre i*Reused.ann j= -(Reused.ann j*Reused.cre i):=by
  have h:=car_mixed_neg Reused.ann Reused.car_ann j i hij.symm
  rw [Reused.star_ann] at h
  have hh:=congrArg Neg.neg h
  simpa only [neg_neg] using hh.symm

theorem inversePair_cross_commute (i j k l:Fin d) (hik:i≠k) (hil:i≠l) (hjk:j≠k) (hjl:j≠l):
    Commute (inversePairCreator i j) (star (inversePairCreator k l)):=by
  unfold Commute SemiconjBy inversePairCreator
  have he (i:Fin d):star (Reused.cre i)=Reused.ann i:=by rw [←Reused.star_ann,star_star]
  simp only [star_mul,he]
  exact even_pair_commute _ _ _ _ (inverse_cre_ann_anti i l hil) (inverse_cre_ann_anti i k hik)
    (inverse_cre_ann_anti j l hjl) (inverse_cre_ann_anti j k hjk)

theorem inversePair_cre_commute (i j k l:Fin d):Commute (inversePairCreator i j) (inversePairCreator k l):=by
  exact even_pair_commute _ _ _ _ (inverse_cre_anti i k) (inverse_cre_anti i l) (inverse_cre_anti j k) (inverse_cre_anti j l)

theorem inverseRotation_star_commute (θ:ℝ) (A:MajoranaOp (d+d)) (hA:Commute A (majoranaRotation d θ)):
    Commute (star A) (majoranaRotation d θ):=by
  let R:=majoranaRotation d θ
  have hl:star R*R=1:=majoranaRotationProduct_unitary θ _
  have hr:R*star R=1:=majoranaRotationProduct_unitary_right θ _
  have hc:=hA.star_star.eq
  change star A*star R=star R*star A at hc
  change star A*R=R*star A
  calc
    _ = R*(star R*star A)*R:=by rw [←mul_assoc,hr,one_mul]
    _ = R*(star A*star R)*R:=by rw [hc]
    _ = _:=by rw [mul_assoc,mul_assoc,hl,mul_one]

theorem inversePlaneRotation_commute (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (t θ:ℝ):
    Commute (inversePairRotation (Fin.castAdd d i) (Fin.castAdd d j) ζ t *
      inversePairRotation (Fin.natAdd d i) (Fin.natAdd d j) ζ t) (majoranaRotation d θ):=by
  let C:=ζ • inversePairCreator (Fin.castAdd d i) (Fin.castAdd d j)
  let E:=ζ • inversePairCreator (Fin.natAdd d i) (Fin.natAdd d j)
  let A:=C-star C
  let B:=E-star E
  have hC:C*C=0:=inversePhaseCreator_sq _ _ _
  have hE:E*E=0:=inversePhaseCreator_sq _ _ _
  have hCc:C*star C*C=C:=inversePhaseCreator_triple _ _ (fun h=>hij (Fin.castAdd_injective _ _ h)) _ hζ
  have hEe:E*star E*E=E:=inversePhaseCreator_triple _ _ (fun h=>hij (Fin.natAdd_injective _ _ h)) _ hζ
  have hce:Commute C E:=(inversePair_cre_commute _ _ _ _).smul_left _ |>.smul_right _
  have hces:Commute C (star E):=by
    unfold C E
    rw [star_smul]
    exact (inversePair_cross_commute _ _ _ _ (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)).smul_left _ |>.smul_right _
  have hcse:Commute (star C) E:=by simpa only [star_star] using hces.star_star
  have hAB:Commute A B:=(hce.sub_right hces).sub_left (hcse.sub_right hce.star_star)
  have hs:Commute (C+E) (majoranaRotation d θ):=by
    unfold C E
    rw [←smul_add]
    exact (inverseRotation_pair_sum θ i j).smul_left ζ
  have hS:Commute (A+B) (majoranaRotation d θ):=by
    have hss:=inverseRotation_star_commute θ (C+E) hs
    unfold A B
    rw [show C-star C+(E-star E)=C+E-star (C+E) by rw [star_add]; abel]
    exact hs.sub_left hss
  change Commute (generalRotation C (Real.cos t) (Real.sin t)*generalRotation E (Real.cos t) (Real.sin t)) (majoranaRotation d θ)
  rw [inverse_rotation_polynomial C hC,inverse_rotation_polynomial E hE]
  apply inverse_plane_poly_commute A B _ hAB (inverse_skew_cube C hC hCc) (inverse_skew_cube E hE hEe) _ _ _ hS
  push_cast
  exact_mod_cast (show Real.sin t^2=2*(1-Real.cos t)-(1-Real.cos t)^2 by nlinarith [Real.sin_sq_add_cos_sq t])

theorem inversePlane_mixed_return (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (t θ:ℝ) (x y:Reused.Fk (Fin d)):
    ⟪blockTensor (inversePairRotation i j ζ t x) (inversePairRotation i j ζ t y),
      majoranaRotation d θ (blockTensor (inversePairRotation i j ζ t x) (inversePairRotation i j ζ t y))⟫_ℂ=
    ⟪blockTensor x y,majoranaRotation d θ (blockTensor x y)⟫_ℂ:=by
  let L:=inversePairRotation (Fin.castAdd d i) (Fin.castAdd d j) ζ t
  let R:=inversePairRotation (Fin.natAdd d i) (Fin.natAdd d j) ζ t
  let U:=L*R
  let v:=blockTensor x y
  have hl:star L*L=1:=inversePairRotation_unitary _ _ (fun h=>hij (Fin.castAdd_injective _ _ h)) _ hζ _
  have hr:star R*R=1:=inversePairRotation_unitary _ _ (fun h=>hij (Fin.natAdd_injective _ _ h)) _ hζ _
  have hu:star U*U=1:=by unfold U; rw [star_mul,mul_assoc,←mul_assoc (star L),hl,one_mul,hr]
  have uv:U v=blockTensor (inversePairRotation i j ζ t x) (inversePairRotation i j ζ t y):=by
    unfold U L R v
    rw [mul_apply_eq_comp,inversePairRotation_right,inversePairRotation_left]
  have hc:Commute U (majoranaRotation d θ):=inversePlaneRotation_commute i j hij ζ hζ t θ
  rw [←uv]
  change ⟪U v,majoranaRotation d θ (U v)⟫_ℂ=⟪v,majoranaRotation d θ v⟫_ℂ
  rw [←mul_apply_eq_comp,hc.symm.eq,mul_apply_eq_comp]
  calc
    _ = ⟪v,star U (U (majoranaRotation d θ v))⟫_ℂ:=by rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]; rfl
    _ = _:=by rw [←mul_apply_eq_comp,hu,one_apply_eq_self]

theorem inversePlane_return (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (t θ:ℝ) (x:Reused.Fk (Fin d)):
    majoranaRotationReturn (inversePairRotation i j ζ t x) θ=majoranaRotationReturn x θ:=
  congrArg Complex.re (inversePlane_mixed_return i j hij ζ hζ t θ x x)

end YangEvenCuts
