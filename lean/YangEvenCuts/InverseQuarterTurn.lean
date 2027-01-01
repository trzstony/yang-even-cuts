import YangEvenCuts.InverseModeReturn
import YangEvenCuts.InverseGaugeParity
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1500000
variable {d:ℕ}

theorem inverseParity_exteriorWord (L:List (Fin d)):
    fockParity d (physicalExteriorWord L)=(-1:ℂ)^L.length • physicalExteriorWord L:=by
  induction L with
  | nil =>
    have hv:IsEvenFock (fockDelta (∅:Finset (Fin d))):=by
      intro S hS
      rw [fockDelta_apply,ite_eq_right (by intro h; subst S; simp at hS)]
    simpa only [physicalExteriorWord_nil,List.length_nil,pow_zero,one_smul] using fockParity_even _ hv
  | cons i L ih =>
    rw [physicalExteriorWord_cons,←mul_apply_eq_comp,fockParity_cre,LinearMap.neg_apply,mul_apply_eq_comp,ih,map_smul,List.length_cons,pow_succ',mul_smul,neg_one_smul]

theorem inverseQuarter_star_vacuum :
    star (majoranaRotation d (Real.pi/2)) (fockDelta ∅)=fockDelta ∅:=by
  have hv:=inverseRotation_vacuum (d:=d) (Real.pi/2) (by positivity) le_rfl
  calc
    _=star (majoranaRotation d (Real.pi/2)) (majoranaRotation d (Real.pi/2) (fockDelta ∅)):=by rw [hv]
    _=_:=by rw [←mul_apply_eq_comp,show star (majoranaRotation d (Real.pi/2))*majoranaRotation d (Real.pi/2)=1 from majoranaRotationProduct_unitary _ _,one_apply_eq_self]

theorem inverseQuarter_creL (i:Fin d):
    star (majoranaRotation d (Real.pi/2))*Reused.cre (Fin.castAdd d i)=Reused.cre (Fin.natAdd d i)*star (majoranaRotation d (Real.pi/2)):=by
  simpa using inverseRotation_star_creL (Real.pi/2) i

theorem inverseQuarter_creR (i:Fin d):
    star (majoranaRotation d (Real.pi/2))*Reused.cre (Fin.natAdd d i)= -(Reused.cre (Fin.castAdd d i)*star (majoranaRotation d (Real.pi/2))) :=by
  simpa using inverseRotation_star_creR (Real.pi/2) i

theorem inverseQuarter_vac_word (K:List (Fin d)):
    star (majoranaRotation d (Real.pi/2)) (blockTensor (fockDelta ∅) (physicalExteriorWord K))=
      (-1:ℂ)^K.length • blockTensor (physicalExteriorWord K) (fockDelta ∅):=by
  induction K with
  | nil => simp only [physicalExteriorWord_nil,List.length_nil,pow_zero,one_smul,inverseBlock_delta,show blockUnion (∅:Finset (Fin d)) ∅=∅ by simp [blockUnion],inverseQuarter_star_vacuum]
  | cons i K ih =>
    have hv:fockParity d (fockDelta ∅)=fockDelta ∅:=by simpa only [physicalExteriorWord_nil,List.length_nil,pow_zero,one_smul] using inverseParity_exteriorWord (d:=d) []
    rw [physicalExteriorWord_cons,←show Reused.cre (Fin.natAdd d i) (blockTensor (fockDelta ∅) (physicalExteriorWord K))=blockTensor (fockDelta ∅) (Reused.cre i (physicalExteriorWord K)) by rw [blockTensor_cre_right,hv],
      ←mul_apply_eq_comp,inverseQuarter_creR,LinearMap.neg_apply,mul_apply_eq_comp,ih,map_smul,blockTensor_cre_left,List.length_cons,pow_succ',mul_smul,neg_one_smul]

theorem inverseQuarter_words (L K:List (Fin d)):
    star (majoranaRotation d (Real.pi/2)) (blockTensor (physicalExteriorWord L) (physicalExteriorWord K))=
      (-1:ℂ)^(K.length+L.length*K.length) • blockTensor (physicalExteriorWord K) (physicalExteriorWord L):=by
  induction L with
  | nil => simpa only [physicalExteriorWord_nil,List.length_nil,zero_mul,add_zero] using inverseQuarter_vac_word K
  | cons i L ih =>
    rw [physicalExteriorWord_cons,←blockTensor_cre_left,←mul_apply_eq_comp,inverseQuarter_creL,mul_apply_eq_comp,ih,map_smul,blockTensor_cre_right,inverseParity_exteriorWord,blockTensor_smul_left',smul_smul,←pow_add,List.length_cons]
    congr 2
    ring

theorem inverseQuarter_delta (S T:Finset (Fin d)):
    star (majoranaRotation d (Real.pi/2)) (blockTensor (fockDelta S) (fockDelta T))=
      (-1:ℂ)^(T.card+S.card*T.card) • blockTensor (fockDelta T) (fockDelta S):=by
  have h:=inverseQuarter_words (d:=d) S.sort T.sort
  simp only [physicalExteriorWord_sorted,Finset.length_sort] at h
  exact h

theorem inverseQuarter_even (f:Reused.Fk (Fin d)) (hf:IsEvenFock f):
    star (majoranaRotation d (Real.pi/2)) (blockTensor f f)=blockTensor f f:=by
  conv_lhs=>rw [fockDelta_expansion f]
  conv_rhs=>rw [fockDelta_expansion f]
  simp only [inverseBlock_sum_left,inverseBlock_sum_right,blockTensor_smul_left',blockTensor_smul_right',Finset.smul_sum,map_sum,map_smul,inverseQuarter_delta]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  by_cases h:Even T.card
  · rw [inverse_neg_pow_even _ (h.add (h.mul_left _)),one_smul,smul_smul,smul_smul,mul_comm (f T) (f S)]
  · simp [hf T h]

end YangEvenCuts
