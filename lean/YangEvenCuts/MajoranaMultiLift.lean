import YangEvenCuts.MajoranaMultiProjection
import YangEvenCuts.MajoranaMixedExpansion
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
variable {d e:ℕ}

noncomputable def multiRightSlice (z:Reused.Fk (Fin (d+e))) (I:Finset (Fin d)):Reused.Fk (Fin e):=
  WithLp.toLp 2 (fun J=>z (blockUnion I J))

theorem multiRightSlice_tensor (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)) (I:Finset (Fin d)):
    multiRightSlice (blockTensor x y) I=x I • y:=by
  ext J
  exact blockTensor_apply x y I J

/-- Graded right lift of a single odd operator on the remaining copies.
The parity on the first block is the Jordan-Wigner sign. -/
noncomputable def multiRightLift (B:MajoranaOp e):MajoranaOp (d+e) where
  toFun z:=WithLp.toLp 2 (fun S=>(-1:ℂ)^(blockLeft S).card * B (multiRightSlice z (blockLeft S)) (blockRight S))
  map_add' x y:=by
    ext S
    have hh:multiRightSlice (x+y) (blockLeft S)=multiRightSlice x (blockLeft S)+multiRightSlice y (blockLeft S):=rfl
    simp only [PiLp.add_apply]
    change (-1:ℂ)^(blockLeft S).card * B (multiRightSlice (x+y) (blockLeft S)) (blockRight S)=_
    rw [hh,map_add]
    simp only [PiLp.add_apply,mul_add]
  map_smul' c x:=by
    ext S
    have hh:multiRightSlice (c • x) (blockLeft S)=c • multiRightSlice x (blockLeft S):=rfl
    change (-1:ℂ)^(blockLeft S).card * B (multiRightSlice (c • x) (blockLeft S)) (blockRight S)=_
    rw [hh,map_smul]
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]
    ring

theorem multiRightLift_tensor (B:MajoranaOp e) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)):
    multiRightLift B (blockTensor x y)=blockTensor (fockParity d x) (B y):=by
  ext S
  change (-1:ℂ)^(blockLeft S).card * B (multiRightSlice (blockTensor x y) (blockLeft S)) (blockRight S)=_
  rw [multiRightSlice_tensor,map_smul]
  simp only [PiLp.smul_apply,smul_eq_mul]
  conv_rhs=>rw [←blockUnion_split S]
  rw [blockTensor_apply,fockParity,fockD_apply,fockWeight_const]
  norm_num
  ring

theorem multiTensor_majorana_left (j:Fin (d+d)) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)):
    majorana (d+e) (multiLabelLeft (e:=e) j) (blockTensor x y)=blockTensor (majorana d j x) y:=by
  ext S
  rw [←blockUnion_split S]
  change multiOutputSlice (majorana (d+e) (multiLabelLeft (e:=e) j) (blockTensor x y)) (blockRight S) (blockLeft S)=_
  rw [multiOutputSlice_majorana_left]
  have hh:multiOutputSlice (blockTensor x y) (blockRight S)=y (blockRight S) • x:=by
    ext T
    change blockTensor x y (blockUnion T (blockRight S))=_
    rw [blockTensor_apply,PiLp.smul_apply,smul_eq_mul,mul_comm]
  rw [hh,map_smul,PiLp.smul_apply,smul_eq_mul,blockTensor_apply,mul_comm]

theorem multiTensor_smul_left (a:ℂ) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)):
    blockTensor (a • x) y=a • blockTensor x y:=by
  ext U
  rw [←blockUnion_split U,blockTensor_apply,PiLp.smul_apply,PiLp.smul_apply,blockTensor_apply]
  simp only [smul_eq_mul]
  ring

theorem multiTensor_inner (x z:Reused.Fk (Fin d)) (y w:Reused.Fk (Fin e)):
    ⟪blockTensor x y,blockTensor z w⟫_ℂ=⟪x,z⟫_ℂ*⟪y,w⟫_ℂ:=by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  calc
    _=∑ P:Finset (Fin d)×Finset (Fin e),(z P.1*star (x P.1))*(w P.2*star (y P.2)):=by
      apply Fintype.sum_equiv (blockSetEquiv d e)
      intro S
      change (z (blockLeft S)*w (blockRight S))*star (x (blockLeft S)*y (blockRight S))=(z (blockLeft S)*star (x (blockLeft S)))*(w (blockRight S)*star (y (blockRight S)))
      rw [star_mul]
      ring
    _=_:=by rw [Fintype.sum_prod_type,Finset.sum_mul]; simp_rw [Finset.mul_sum]; rfl

end YangEvenCuts
