import YangEvenCuts.InversePlaneAction
import YangEvenCuts.InverseMode
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d n:ℕ}

theorem inverseBlock_delta (S T:Finset (Fin d)):
    blockTensor (fockDelta S) (fockDelta T)=fockDelta (blockUnion S T):=by
  ext U
  rw [←blockUnion_split U,blockTensor_apply,fockDelta_apply,fockDelta_apply,fockDelta_apply]
  simp only [blockUnion_eq_iff]
  by_cases h:blockLeft U=S <;> by_cases h':blockRight U=T <;> simp [h,h']

theorem inverseBlock_sum_left {ι:Type*} (s:Finset ι) (f:ι→Reused.Fk (Fin d)) (y:Reused.Fk (Fin d)):
    blockTensor (∑ i∈s,f i) y=∑ i∈s,blockTensor (f i) y:=by
  ext U
  rw [←blockUnion_split U,blockTensor_apply]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,blockTensor_apply,Finset.sum_mul]

theorem inverseBlock_sum_right {ι:Type*} (s:Finset ι) (f:ι→Reused.Fk (Fin d)) (x:Reused.Fk (Fin d)):
    blockTensor x (∑ i∈s,f i)=∑ i∈s,blockTensor x (f i):=by
  ext U
  rw [←blockUnion_split U,blockTensor_apply]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,blockTensor_apply,Finset.mul_sum]

noncomputable def inverseTensorMap (A B:MajoranaOp d):MajoranaOp (d+d) where
  toFun x := ∑ S:Finset (Fin (d+d)),x S • blockTensor (A (fockDelta (blockLeft S))) (B (fockDelta (blockRight S)))
  map_add' x y:=by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x:=by simp only [PiLp.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem inverseTensorMap_apply (A B:MajoranaOp d) (x:Reused.Fk (Fin (d+d))):
    inverseTensorMap A B x=∑ S:Finset (Fin (d+d)),x S • blockTensor (A (fockDelta (blockLeft S))) (B (fockDelta (blockRight S))):=rfl

theorem inverseTensorMap_block (A B:MajoranaOp d) (x y:Reused.Fk (Fin d)):
    inverseTensorMap A B (blockTensor x y)=blockTensor (A x) (B y):=by
  rw [inverseTensorMap_apply]
  rw [Fintype.sum_equiv (blockSetEquiv d d) (fun S:Finset (Fin (d+d))=>blockTensor x y S • blockTensor (A (fockDelta (blockLeft S))) (B (fockDelta (blockRight S)))) (fun P:Finset (Fin d)×Finset (Fin d)=>
    (x P.1*y P.2) • blockTensor (A (fockDelta P.1)) (B (fockDelta P.2))) (fun S=>rfl)]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [fockDelta_expansion x,fockDelta_expansion y]
  simp only [map_sum,map_smul,inverseBlock_sum_left,inverseBlock_sum_right,blockTensor_smul_left',blockTensor_smul_right',smul_smul]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  rw [mul_comm]

theorem inverseTensorMap_ext (A B:MajoranaOp (d+d)) (h:∀ x y:Reused.Fk (Fin d),A (blockTensor x y)=B (blockTensor x y)):A=B:=by
  apply LinearMap.ext
  intro f
  conv_lhs => rw [fockDelta_expansion f]
  conv_rhs => rw [fockDelta_expansion f]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro S hS
  rw [←blockUnion_split S,←inverseBlock_delta]
  exact congrArg (fun z=>f (blockUnion (blockLeft S) (blockRight S)) • z) (h _ _)

end YangEvenCuts
