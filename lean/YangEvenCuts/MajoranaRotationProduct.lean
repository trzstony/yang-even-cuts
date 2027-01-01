import YangEvenCuts.MajoranaDoubled
import YangEvenCuts.TwoCopySubsetExp

namespace YangEvenCuts
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def majoranaRotationFactor (θ:ℝ) (j:Fin (d+d)) : MajoranaOp (d+d) :=
  (Real.cos (θ/2):ℂ) • 1+(Real.sin (θ/2):ℂ) • majoranaD j

theorem majoranaRotationFactor_commute (θ:ℝ) (i j:Fin (d+d)) :
    Commute (majoranaRotationFactor θ i) (majoranaRotationFactor θ j) := by
  unfold majoranaRotationFactor
  exact (((Commute.one_left _).smul_left _).smul_right _).add_right
    (((Commute.one_left _).smul_left _).smul_right _) |>.add_left
    ((((Commute.one_right _).smul_left _).smul_right _).add_right
      (((majoranaD_commute i j).smul_left _).smul_right _))

theorem majoranaRotationProduct_eq (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) (s:Finset (Fin d)) :
    physicalRotationWeighted (fun _=>Real.cos θ/Real.sin θ) s =
      commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (blockUnion s s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [physicalRotationWeighted,Finset.noncommProd_empty]
    simp [commutingProduct,blockUnion,Finset.noncommProd_empty]
  | insert i s hi ih =>
    rw [physicalRotationWeighted,Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    change generalRotation (physicalTransfer i) _ _ * physicalRotationWeighted _ s = _
    rw [(rotation_angle_parameters θ hθ hθπ).1,(rotation_angle_parameters θ hθ hθπ).2,ih]
    rw [← blockUnion_insert_right,← blockUnion_insert_left]
    rw [commutingProduct_insert _ _ _ _ (by simp only [Finset.mem_insert,blockUnion_mem_right,hi,(castAdd_ne_natAdd i i).symm,or_false,not_false_eq_true]),
      commutingProduct_insert _ _ _ _ (by simpa only [blockUnion_mem_left] using hi)]
    rw [← mul_assoc,(majoranaRotationFactor_commute θ (Fin.natAdd d i) (Fin.castAdd d i)).eq]
    exact congrArg (fun A=>A*commutingProduct _ _ (blockUnion s s)) (majoranaD_local_rotation i θ).symm

theorem blockUnion_univ_self (d:ℕ) :
    blockUnion (Finset.univ:Finset (Fin d)) (Finset.univ:Finset (Fin d))=Finset.univ := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp only [blockUnion_mem_left,Finset.mem_univ]
  · intro j; simp only [blockUnion_mem_right,Finset.mem_univ]

theorem majoranaRotationProduct_univ (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) :
    physicalRotationWeighted (fun _ : Fin d=>Real.cos θ/Real.sin θ) Finset.univ =
      commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) Finset.univ := by
  rw [majoranaRotationProduct_eq θ hθ hθπ,blockUnion_univ_self]

theorem commutingProduct_smul' {α A:Type*} [DecidableEq α] [Ring A] [Algebra ℂ A]
    (f:α→A) (hc:∀ i j,Commute (f i) (f j)) (a:ℂ) (s:Finset α) :
    commutingProduct (fun i=>a • f i) (fun i j=>(hc i j).smul_left a |>.smul_right a) s=
      a^s.card • commutingProduct f hc s := by
  induction s using Finset.induction_on with
  | empty => simp [commutingProduct,Finset.noncommProd_empty]
  | insert i s hi ih =>
    rw [commutingProduct_insert _ _ _ _ hi,commutingProduct_insert _ _ _ _ hi,ih,Finset.card_insert_of_notMem hi,
      pow_succ,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm a]

theorem majoranaRotationFactor_scaled (θ:ℝ) (hc:Real.cos (θ/2)≠0) (j:Fin (d+d)) :
    majoranaRotationFactor θ j=(Real.cos (θ/2):ℂ) • (1+(Real.tan (θ/2):ℂ) • majoranaD j) := by
  unfold majoranaRotationFactor
  rw [smul_add,smul_smul,← Complex.ofReal_mul,Real.tan_eq_sin_div_cos]
  congr 2
  field_simp

theorem majoranaRotationProduct_expansion (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) :
    physicalRotationWeighted (fun _ : Fin d=>Real.cos θ/Real.sin θ) Finset.univ =
      (Real.cos (θ/2):ℂ)^(d+d) •
        ∑ S:Finset (Fin (d+d)), (Real.tan (θ/2):ℂ)^S.card • commutingProduct majoranaD majoranaD_commute S := by
  have hc:Real.cos (θ/2)≠0:=(Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).ne'
  rw [majoranaRotationProduct_univ θ hθ hθπ]
  have he: (fun j:Fin (d+d)=>majoranaRotationFactor θ j)=
      fun j=> (Real.cos (θ/2):ℂ) • (1+(Real.tan (θ/2):ℂ) • majoranaD j) := funext (majoranaRotationFactor_scaled θ hc)
  unfold commutingProduct
  rw [Finset.noncommProd_congr rfl (fun i _=>congrFun he i)]
  change commutingProduct _ (fun i j=>(commute_one_add_smul (majoranaD_commute i j) _ _).smul_left _ |>.smul_right _) _=_
  rw [commutingProduct_smul' _ (fun i j=>commute_one_add_smul (majoranaD_commute i j) _ _)]
  simp only [Finset.card_univ,Fintype.card_fin]
  congr 1
  unfold commutingProduct
  rw [one_add_product_powerset _ (fun i j=>(majoranaD_commute i j).smul_left _ |>.smul_right _)]
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro S _
  exact commutingProduct_smul' majoranaD majoranaD_commute _ S

end
end YangEvenCuts
