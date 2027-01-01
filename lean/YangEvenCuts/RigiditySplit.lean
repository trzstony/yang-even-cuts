import YangEvenCuts.RigidityComparableAssembly
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

noncomputable def rigidityPaired (x:PlaneFock n):PlaneFock n:=rigidityIndex 0 x
noncomputable def rigidityOff (x:PlaneFock n):PlaneFock n:=x-rigidityPaired x

theorem rigidity_split (x:PlaneFock n):x=rigidityPaired x+rigidityOff x:=by unfold rigidityOff; abel

theorem rigidityPaired_support (p:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    sectorPairedSupport p (rigidityPaired x):=by
  intro S hS
  obtain ⟨h,hxS⟩:=rigidityIndex_support 0 x S hS
  have hs:subsetSingles S=∅:=Finset.card_eq_zero.mp (by simpa using h)
  have H:=sectorFull_singles_union S
  rw [hs,Finset.empty_union] at H
  refine ⟨sectorFullPlanes S,?_,H.symm⟩
  have HH:=sectorFull_card S
  rw [hx S hxS,hs,Finset.card_empty,zero_add] at HH
  omega

theorem rigidityOff_paired_zero (x:PlaneFock n) (I:Finset (Fin n)):
    rigidityOff x (pairCoords I)=0:=by
  unfold rigidityOff rigidityPaired
  rw [PiLp.sub_apply,rigidityIndex_apply,subsetSingles_paired,Finset.card_empty,mul_zero,if_pos rfl,sub_self]

theorem rigidityOff_support (p:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    sectorGradeSupport p (rigidityOff x):=by
  intro S hS
  by_contra H
  have hz:x S=0:=by by_contra HH; exact H (hx S HH)
  unfold rigidityOff rigidityPaired at hS
  rw [PiLp.sub_apply,rigidityIndex_apply,hz] at hS
  simp at hS

theorem rigiditySplit_orthogonal (x:PlaneFock n):
    Inner.inner ℂ (rigidityPaired x) (rigidityOff x)=0:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro S hS
  simp only [rigidityOff,rigidityPaired,PiLp.sub_apply,rigidityIndex_apply]
  split_ifs <;> simp

theorem rigiditySplit_norm (x:PlaneFock n):
    ‖rigidityPaired x‖^2+‖rigidityOff x‖^2=‖x‖^2:=by
  conv_rhs => rw [rigidity_split x,norm_add_sq (𝕜:=ℂ),rigiditySplit_orthogonal]
  simp [add_comm]

end YangEvenCuts
