import YangEvenCuts.InverseModeCovariance
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n d:ℕ}

theorem inverseRotation_star_creL (θ:ℝ) (i:Fin d):
    star (majoranaRotation d θ)*Reused.cre (Fin.castAdd d i)=
      ((Real.cos θ:ℂ) • Reused.cre (Fin.castAdd d i)+(Real.sin θ:ℂ) • Reused.cre (Fin.natAdd d i))*star (majoranaRotation d θ):=by
  have h:=congrArg (fun A:MajoranaOp (d+d)=>A*star (majoranaRotation d θ)) (inverseRotation_cre_left θ i)
  rw [mul_assoc (star (majoranaRotation d θ)*Reused.cre _),show majoranaRotation d θ*star (majoranaRotation d θ)=1 from majoranaRotationProduct_unitary_right θ _,mul_one] at h
  exact h

theorem inverseRotation_star_creR (θ:ℝ) (i:Fin d):
    star (majoranaRotation d θ)*Reused.cre (Fin.natAdd d i)=
      ((Real.cos θ:ℂ) • Reused.cre (Fin.natAdd d i)-(Real.sin θ:ℂ) • Reused.cre (Fin.castAdd d i))*star (majoranaRotation d θ):=by
  have h:=congrArg (fun A:MajoranaOp (d+d)=>A*star (majoranaRotation d θ)) (inverseRotation_cre_right θ i)
  rw [mul_assoc (star (majoranaRotation d θ)*Reused.cre _),show majoranaRotation d θ*star (majoranaRotation d θ)=1 from majoranaRotationProduct_unitary_right θ _,mul_one] at h
  exact h

theorem inverseRotation_star_modeCreL (e:Frame (2*n)) (θ:ℝ) (i:Fin (2*n)):
    star (majoranaRotation (2*n) θ)*inverseModeCreL e i=
      ((Real.cos θ:ℂ) • inverseModeCreL e i+(Real.sin θ:ℂ) • inverseModeCreR e i)*star (majoranaRotation (2*n) θ):=by
  unfold inverseModeCreL inverseModeCreR
  simp only [Finset.mul_sum,mul_smul_comm,inverseRotation_star_creL,add_mul,smul_mul_assoc,Finset.sum_mul,Finset.smul_sum,smul_smul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  module

theorem inverseRotation_star_modeCreR (e:Frame (2*n)) (θ:ℝ) (i:Fin (2*n)):
    star (majoranaRotation (2*n) θ)*inverseModeCreR e i=
      ((Real.cos θ:ℂ) • inverseModeCreR e i-(Real.sin θ:ℂ) • inverseModeCreL e i)*star (majoranaRotation (2*n) θ):=by
  unfold inverseModeCreL inverseModeCreR
  simp only [Finset.mul_sum,mul_smul_comm,inverseRotation_star_creR,sub_mul,smul_mul_assoc,Finset.sum_mul,Finset.smul_sum,smul_smul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  module

theorem inverseFockMap_ext_cre (A B:MajoranaOp d) (T:Fin d→MajoranaOp d)
    (hA:∀ i,A*Reused.cre i=T i*A) (hB:∀ i,B*Reused.cre i=T i*B) (hv:A (fockDelta ∅)=B (fockDelta ∅)):
    A=B:=by
  have hword (L:List (Fin d)):A (physicalExteriorWord L)=B (physicalExteriorWord L):=by
    induction L with
    | nil=>exact hv
    | cons i L ih=>
      rw [physicalExteriorWord_cons,←mul_apply_eq_comp,hA,mul_apply_eq_comp,ih,←mul_apply_eq_comp,←hB,mul_apply_eq_comp]
  apply LinearMap.ext
  intro f
  conv_lhs=>rw [fockDelta_expansion f]
  conv_rhs=>rw [fockDelta_expansion f]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro S hS
  rw [←physicalExteriorWord_sorted,hword]

theorem inverseModeRotation_commute (e:Frame (2*n)) (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2):
    Commute (inverseModeDouble e) (star (majoranaRotation (2*n) θ)):=by
  let B:=inverseModeDouble e
  let R:=majoranaRotation (2*n) θ
  let T:Fin ((2*n)+(2*n))→MajoranaOp ((2*n)+(2*n)):=Fin.addCases
    (fun i=>(Real.cos θ:ℂ) • inverseModeCreL e i+(Real.sin θ:ℂ) • inverseModeCreR e i)
    (fun i=>(Real.cos θ:ℂ) • inverseModeCreR e i-(Real.sin θ:ℂ) • inverseModeCreL e i)
  have hv:R (fockDelta ∅)=fockDelta ∅:=inverseRotation_vacuum θ hθ hπ
  have hR:star R*R=1:=majoranaRotationProduct_unitary θ _
  have hs:star R (fockDelta ∅)=fockDelta ∅:=by
    calc
      _ = star R (R (fockDelta ∅)):=by rw [hv]
      _ = _:=by rw [←mul_apply_eq_comp,hR,one_apply_eq_self]
  change B*star R=star R*B
  apply inverseFockMap_ext_cre _ _ T
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change B*star R*Reused.cre (Fin.castAdd (2*n) j)=_ 
      rw [mul_assoc,inverseRotation_star_creL,←mul_assoc,mul_add,mul_smul_comm,mul_smul_comm,inverseModeDouble_left,inverseModeDouble_right]
      simp only [T,Fin.addCases_left,add_mul,smul_mul_assoc,mul_assoc,B,R]
    · intro j
      change B*star R*Reused.cre (Fin.natAdd (2*n) j)=_
      rw [mul_assoc,inverseRotation_star_creR,←mul_assoc,mul_sub,mul_smul_comm,mul_smul_comm,inverseModeDouble_right,inverseModeDouble_left]
      simp only [T,Fin.addCases_right,sub_mul,smul_mul_assoc,mul_assoc,B,R]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change star R*B*Reused.cre (Fin.castAdd (2*n) j)=_
      rw [mul_assoc,inverseModeDouble_left,←mul_assoc,inverseRotation_star_modeCreL,mul_assoc]
      simp only [T,Fin.addCases_left,B,R]
    · intro j
      change star R*B*Reused.cre (Fin.natAdd (2*n) j)=_
      rw [mul_assoc,inverseModeDouble_right,←mul_assoc,inverseRotation_star_modeCreR,mul_assoc]
      simp only [T,Fin.addCases_right,B,R]
  · simp only [mul_apply_eq_comp,hs,show B (fockDelta ∅)=fockDelta ∅ from inverseModeDouble_vacuum e]

theorem inverseModeDouble_inner_block (e:Frame (2*n)) (x y u v:PlaneFock n):
    ⟪inverseModeDouble e (blockTensor x y),inverseModeDouble e (blockTensor u v)⟫_ℂ=
      ⟪blockTensor x y,blockTensor u v⟫_ℂ:=by
  unfold inverseModeDouble
  rw [inverseTensorMap_block,inverseTensorMap_block,blockTensor_inner',blockTensor_inner',frameExteriorMap_inner,frameExteriorMap_inner]

theorem inverseModeDouble_inner_delta (e:Frame (2*n)) (S T:Finset (Fin ((2*n)+(2*n)))):
    ⟪inverseModeDouble e (fockDelta S),inverseModeDouble e (fockDelta T)⟫_ℂ=⟪fockDelta S,fockDelta T⟫_ℂ:=by
  have hS:fockDelta S=blockTensor (fockDelta (blockLeft S)) (fockDelta (blockRight S)):=by rw [inverseBlock_delta,blockUnion_split]
  have hT:fockDelta T=blockTensor (fockDelta (blockLeft T)) (fockDelta (blockRight T)):=by rw [inverseBlock_delta,blockUnion_split]
  rw [hS,hT]
  exact inverseModeDouble_inner_block e _ _ _ _

theorem inverseModeDouble_inner (e:Frame (2*n)) (x y:Reused.Fk (Fin ((2*n)+(2*n)))):
    ⟪inverseModeDouble e x,inverseModeDouble e y⟫_ℂ=⟪x,y⟫_ℂ:=by
  conv_lhs=>rw [fockDelta_expansion x,fockDelta_expansion y]
  conv_rhs=>rw [fockDelta_expansion x,fockDelta_expansion y]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,inverseModeDouble_inner_delta]

theorem inverseMode_mixed_return (e:Frame (2*n)) (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2)
    (x y:PlaneFock n):
    ⟪blockTensor (frameExteriorMap e x) (frameExteriorMap e y),majoranaRotation (2*n) θ (blockTensor (frameExteriorMap e x) (frameExteriorMap e y))⟫_ℂ=
      ⟪blockTensor x y,majoranaRotation (2*n) θ (blockTensor x y)⟫_ℂ:=by
  let B:=inverseModeDouble e
  let R:=majoranaRotation (2*n) θ
  let v:=blockTensor x y
  have hB:B v=blockTensor (frameExteriorMap e x) (frameExteriorMap e y):=inverseTensorMap_block _ _ _ _
  have hc:Commute B (star R):=inverseModeRotation_commute e θ hθ hπ
  have hl:star R*R=1:=majoranaRotationProduct_unitary θ _
  have hr:R*star R=1:=majoranaRotationProduct_unitary_right θ _
  have hc':Commute B R:=by
    change B*R=R*B
    calc
      _ = R*(star R*B)*R:=by rw [←mul_assoc,hr,one_mul]
      _ = R*(B*star R)*R:=by rw [hc.eq]
      _ = _:=by rw [mul_assoc,mul_assoc,hl,mul_one]
  rw [←hB]
  change ⟪B v,R (B v)⟫_ℂ=⟪v,R v⟫_ℂ
  rw [←mul_apply_eq_comp,hc'.symm.eq,mul_apply_eq_comp]
  exact inverseModeDouble_inner e _ _

theorem inverseMode_return (e:Frame (2*n)) (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2) (x:PlaneFock n):
    majoranaRotationReturn (frameExteriorMap e x) θ=majoranaRotationReturn x θ:=
  congrArg Complex.re (inverseMode_mixed_return e θ hθ hπ x x)

end YangEvenCuts
