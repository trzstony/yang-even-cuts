import YangEvenCuts.InverseModeReturn
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseRotationFactor_add (θ φ:ℝ) (i:Fin (d+d)):
    majoranaRotationFactor θ i*majoranaRotationFactor φ i=majoranaRotationFactor (θ+φ) i:=by
  unfold majoranaRotationFactor
  rw [show (θ+φ)/2=θ/2+φ/2 by ring,Real.cos_add,Real.sin_add]
  push_cast
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,majoranaD_sq,smul_neg]
  module

theorem inverseRotationFactor_cross_commute (θ φ:ℝ) (i j:Fin (d+d)):
    Commute (majoranaRotationFactor θ i) (majoranaRotationFactor φ j):=by
  unfold majoranaRotationFactor
  apply Commute.add_right
  · exact (Commute.one_right _).smul_right _
  · apply Commute.smul_right
    exact ((Commute.one_left _).smul_left _).add_left ((majoranaD_commute i j).smul_left _)

theorem inverseRotationProduct_cross_commute (θ φ:ℝ) (s:Finset (Fin (d+d))) (i:Fin (d+d)):
    Commute (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s) (majoranaRotationFactor φ i):=by
  induction s using Finset.induction_on with
  | empty =>
    rw [show commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1 from Finset.noncommProd_empty _ _]
    exact Commute.one_left _
  | insert j s hj ih =>
    rw [commutingProduct_insert _ _ _ _ hj]
    exact (inverseRotationFactor_cross_commute θ φ j i).mul_left ih

theorem inverseRotationProduct_add (θ φ:ℝ) (s:Finset (Fin (d+d))):
    commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s*
      commutingProduct (majoranaRotationFactor φ) (majoranaRotationFactor_commute φ) s=
        commutingProduct (majoranaRotationFactor (θ+φ)) (majoranaRotationFactor_commute (θ+φ)) s:=by
  induction s using Finset.induction_on with
  | empty =>
    have h (t:ℝ):commutingProduct (majoranaRotationFactor t) (majoranaRotationFactor_commute t) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h,h,h,one_mul]
  | insert j s hj ih =>
    rw [commutingProduct_insert _ _ _ _ hj,commutingProduct_insert _ _ _ _ hj,commutingProduct_insert _ _ _ _ hj]
    let A:=commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s
    let B:=commutingProduct (majoranaRotationFactor φ) (majoranaRotationFactor_commute φ) s
    change majoranaRotationFactor θ j*A*(majoranaRotationFactor φ j*B)=_
    calc
      _=majoranaRotationFactor θ j*(A*majoranaRotationFactor φ j)*B:=by noncomm_ring
      _=majoranaRotationFactor θ j*(majoranaRotationFactor φ j*A)*B:=by rw [(inverseRotationProduct_cross_commute θ φ s j).eq]
      _=(majoranaRotationFactor θ j*majoranaRotationFactor φ j)*(A*B):=by noncomm_ring
      _=_:=by rw [inverseRotationFactor_add,show A*B=_ from ih]

theorem inverseRotation_add (θ φ:ℝ):majoranaRotation d θ*majoranaRotation d φ=majoranaRotation d (θ+φ):=inverseRotationProduct_add θ φ _

theorem inverseRotation_star (θ:ℝ):star (majoranaRotation d θ)=majoranaRotation d (-θ):=majoranaRotationProduct_star θ _

end YangEvenCuts
