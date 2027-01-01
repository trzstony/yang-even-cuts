import YangEvenCuts.InverseOrbitGroupImage
namespace YangEvenCuts
open Set
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseParityCLM (n:ℕ):InverseCLM n:=LinearMap.toContinuousLinearMap (fockParity (2*n))

theorem inverseGenerator_parity_operator (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A):
    fockParity (2*n)*A=A*fockParity (2*n)∨fockParity (2*n)*A= -(A*fockParity (2*n)):=by
  cases hA with
  | mode e=>
    left
    apply LinearMap.ext
    intro x
    exact (inverseMode_parity_commute e x).symm
  | toggle i=>
    right
    have H:=fockParity_majorana (d:=2*n) (Fin.castAdd (2*n) i)
    rw [majorana_left] at H
    exact H
  | plane i j hij ζ hζ t=>exact Or.inl (inversePairParity_commute i j ζ t).eq

theorem inverseOperatorMonoid_parity (A:InverseCLM n) (hA:A∈inverseOperatorMonoid n):
    inverseParityCLM n*A=A*inverseParityCLM n∨inverseParityCLM n*A= -(A*inverseParityCLM n):=by
  let P:=inverseParityCLM n
  change P*A=A*P∨P*A= -(A*P)
  induction hA using Submonoid.closure_induction with
  | mem B hB=>
    obtain ⟨C,hC,rfl⟩:=hB
    rcases inverseGenerator_parity_operator C hC with H|H
    · left
      apply ContinuousLinearMap.ext
      intro x
      exact congrArg (fun D:EndOp (PlaneFock n)=>D x) H
    · right
      apply ContinuousLinearMap.ext
      intro x
      exact congrArg (fun D:EndOp (PlaneFock n)=>D x) H
  | one=>left; simp
  | mul B C hB hC ihB ihC=>
    rcases ihB with HB|HB <;> rcases ihC with HC|HC
    · left; rw [←mul_assoc,HB,mul_assoc,HC,mul_assoc]
    · right
      rw [←mul_assoc,HB,mul_assoc,HC]
      ext x
      simp only [mul_apply_eq_comp,ContinuousLinearMap.neg_apply,map_neg]
    · right
      rw [←mul_assoc,HB]
      have H:=congrArg (fun A:InverseCLM n=>A* C) HB
      ext x
      simp only [mul_apply_eq_comp,ContinuousLinearMap.neg_apply,map_neg]
      rw [show P (C x)=C (P x) from congrArg (fun D:InverseCLM n=>D x) HC]
    · left
      rw [←mul_assoc,HB]
      ext x
      simp only [mul_apply_eq_comp,ContinuousLinearMap.neg_apply,map_neg]
      rw [show P (C x)= -(C (P x)) from congrArg (fun D:InverseCLM n=>D x) HC,map_neg,neg_neg]

theorem inverseOperatorGroup_parity (A:InverseCLM n) (hA:A∈inverseOperatorGroup n):
    inverseParityCLM n*A=A*inverseParityCLM n∨inverseParityCLM n*A= -(A*inverseParityCLM n):=by
  let P:=inverseParityCLM n
  let S:Set (InverseCLM n):={A|P*A=A*P}∪{A|P*A= -(A*P)}
  have hclosed:IsClosed S:=(isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)).union
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const).neg)
  have hsub:(inverseOperatorMonoid n:Set (InverseCLM n))⊆S:=fun B hB=>inverseOperatorMonoid_parity B hB
  change A∈S
  apply closure_minimal hsub hclosed
  change A∈((inverseOperatorMonoid n).topologicalClosure:Set (InverseCLM n)) at hA
  rwa [Submonoid.coe_topologicalClosure] at hA

end YangEvenCuts
