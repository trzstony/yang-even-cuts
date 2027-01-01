import YangEvenCuts.InverseOddSpan
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

noncomputable def inverseSimpleRotation (X Y:MajoranaOp d) (t:ℝ):MajoranaOp d:=
  (Real.cos t:ℂ) • 1+(Real.sin t:ℂ) • (X*Y)

theorem inverseSimpleRotation_odd (X Y A:MajoranaOp d) (hX:X∈inverseOddSpan d) (hY:Y∈inverseOddSpan d)
    (hA:A∈inverseOddSpan d) (hsX:star X=X) (hsY:star Y=Y) (hXX:X*X=1) (hYY:Y*Y=1)
    (hXY:X*Y= -(Y*X)) (t:ℝ):
    inverseSimpleRotation X Y t*A*star (inverseSimpleRotation X Y t)∈inverseOddSpan d:=by
  let D:=X*Y
  let c:ℂ:=Real.cos t
  let s:ℂ:=Real.sin t
  obtain ⟨α,hα⟩:=inverseOdd_anti_scalar X A hX hA
  obtain ⟨β,hβ⟩:=inverseOdd_anti_scalar Y A hY hA
  have hYX:Y*X= -(X*Y):=by rw [hXY,neg_neg]
  have hDs:star D= -D:=by unfold D; rw [star_mul,hsX,hsY,hYX]
  have hDD:D*D= -1:=by
    unfold D
    calc
      _=X*(Y*X)*Y:=by noncomm_ring
      _= -(X*X)*(Y*Y):=by rw [hYX]; noncomm_ring
      _=_:=by rw [hXX,hYY,neg_mul,one_mul]
  have hXD:X*D=Y:=by unfold D; rw [←mul_assoc,hXX,one_mul]
  have hYD:Y*D= -X:=by
    unfold D
    rw [←mul_assoc,hYX,neg_mul,mul_assoc,hYY,mul_one]
  let L:=α • Y-β • X
  have hL:L∈inverseOddSpan d:=(inverseOddSpan d).sub_mem ((inverseOddSpan d).smul_mem _ hY) ((inverseOddSpan d).smul_mem _ hX)
  have hL_D:L*D= -(α • X)-β • Y:=by
    unfold L
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,hYD,hXD,smul_neg]
  have hDA:D*A=A*D-L:=by
    have hAX:X*A=α • (1:MajoranaOp d)-A*X:=eq_sub_of_add_eq hα
    have hAY:Y*A=β • (1:MajoranaOp d)-A*Y:=eq_sub_of_add_eq hβ
    unfold D L
    calc
      _=X*(Y*A):=by noncomm_ring
      _=X*(β • (1:MajoranaOp d)-A*Y):=by rw [hAY]
      _=β • X-(X*A)*Y:=by rw [mul_sub,mul_smul_comm,mul_one,mul_assoc]
      _=β • X-(α • (1:MajoranaOp d)-A*X)*Y:=by rw [hAX]
      _=A*(X*Y)-(α • Y-β • X):=by rw [sub_mul,smul_mul_assoc,one_mul,mul_assoc]; abel
  have hDAD:D*A*D= -A-L*D:=by rw [hDA,sub_mul,mul_assoc,hDD,mul_neg,mul_one]
  have hcs:c*c+s*s=1:=by
    dsimp [c,s]
    exact_mod_cast (show Real.cos t*Real.cos t+Real.sin t*Real.sin t=1 by nlinarith [Real.sin_sq_add_cos_sq t])
  have hR:inverseSimpleRotation X Y t*A*star (inverseSimpleRotation X Y t)=A-(c*s) • L+(s*s) • (L*D):=by
    change (c • 1+s • D)*A*star (c • 1+s • D)=_
    rw [star_add,star_smul,star_smul,star_one,show star c=c from Complex.conj_ofReal _,show star s=s from Complex.conj_ofReal _,hDs,smul_neg]
    simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,mul_neg,neg_mul,smul_neg,smul_add,smul_sub]
    rw [hDAD,hDA]
    have he:s*s=1-c*c:=by rw [←hcs]; ring
    rw [he]
    module
  rw [hR,hL_D]
  exact (inverseOddSpan d).add_mem ((inverseOddSpan d).sub_mem hA ((inverseOddSpan d).smul_mem _ hL))
    ((inverseOddSpan d).smul_mem _ ((inverseOddSpan d).sub_mem ((inverseOddSpan d).neg_mem ((inverseOddSpan d).smul_mem _ hX)) ((inverseOddSpan d).smul_mem _ hY)))

theorem inverseOddConj_mul (A B X:MajoranaOp d)
    (hA:∀ Y∈inverseOddSpan d,A*Y*star A∈inverseOddSpan d)
    (hB:∀ Y∈inverseOddSpan d,B*Y*star B∈inverseOddSpan d)
    (hX:X∈inverseOddSpan d):(A*B)*X*star (A*B)∈inverseOddSpan d:=by
  rw [star_mul,show A*B*X*(star B*star A)=A*(B*X*star B)*star A by noncomm_ring]
  exact hA _ (hB _ hX)

end YangEvenCuts
