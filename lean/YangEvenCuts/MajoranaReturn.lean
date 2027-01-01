import YangEvenCuts.MajoranaBlockAction
import YangEvenCuts.MajoranaRotationProduct

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def majoranaRotationReturn (f:Reused.Fk (Fin d)) (θ:ℝ) : ℝ :=
  (⟪blockTensor f f,commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ)
    Finset.univ (blockTensor f f)⟫_ℂ).re

theorem majoranaRotationReturn_physical (f:Reused.Fk (Fin d)) (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) :
    majoranaRotationReturn f θ =
      (⟪blockTensor f f,physicalRotationWeighted (fun _=>Real.cos θ/Real.sin θ) Finset.univ (blockTensor f f)⟫_ℂ).re := by
  rw [majoranaRotationReturn,majoranaRotationProduct_univ θ hθ hθπ]

theorem majoranaRotationReturn_formula_pos (f:Reused.Fk (Fin d)) (hf:IsEvenFock f)
    (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) :
    majoranaRotationReturn f θ =
      (Real.cos (θ/2))^(d+d)*majoranaMomentPoly f (Real.tan (θ/2)) := by
  rw [majoranaRotationReturn_physical f θ hθ hθπ,majoranaRotationProduct_expansion θ hθ hθπ]
  simp only [LinearMap.smul_apply,inner_smul_right,LinearMap.sum_apply,inner_sum,majoranaDProduct_moment f hf,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re,majoranaMomentPoly,mul_comm (Real.tan (θ/2) ^ _)]

theorem majoranaMoment_empty (f:Reused.Fk (Fin d)) :
    majoranaMoment f ∅=‖f‖^2 := by
  simp [majoranaMoment,majoranaMomentC,majoranaMonomial,← Complex.ofReal_pow]

theorem majoranaRotationReturn_zero (f:Reused.Fk (Fin d)) :
    majoranaRotationReturn f 0=‖f‖^4 := by
  have h:∀ s:Finset (Fin (d+d)),
      commutingProduct (majoranaRotationFactor 0) (majoranaRotationFactor_commute 0) s=1:=by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Finset.noncommProd_empty _ _
    | insert i s hi ih => rw [commutingProduct_insert _ _ _ _ hi,ih]; simp [majoranaRotationFactor]
  rw [majoranaRotationReturn,h,one_apply_eq_self,show (⟪blockTensor f f,blockTensor f f⟫_ℂ).re=‖blockTensor f f‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,blockTensor_norm_sq]
  ring

theorem majoranaMomentPoly_zero (f:Reused.Fk (Fin d)) :
    majoranaMomentPoly f 0=‖f‖^4 := by
  unfold majoranaMomentPoly
  rw [Finset.sum_eq_single (∅:Finset (Fin (d+d)))]
  · rw [majoranaMoment_empty]; simp; ring
  · intro S _ hS
    have h: S.card≠0:=fun hh=>hS (Finset.card_eq_zero.mp hh)
    simp [zero_pow h]
  · simp

theorem majoranaRotationReturn_formula (f:Reused.Fk (Fin d)) (hf:IsEvenFock f)
    (θ:ℝ) (hθ:0≤θ) (hθπ:θ≤Real.pi/2) :
    majoranaRotationReturn f θ=(1+Real.tan (θ/2)^2)⁻¹^d*majoranaMomentPoly f (Real.tan (θ/2)) := by
  rcases eq_or_lt_of_le hθ with rfl|hp
  · simp [majoranaRotationReturn_zero,majoranaMomentPoly_zero]
  rw [majoranaRotationReturn_formula_pos f hf θ hp hθπ]
  have hc:Real.cos (θ/2)≠0:=(Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).ne'
  have h: (Real.cos (θ/2))^2=(1+Real.tan (θ/2)^2)⁻¹:=by
    rw [Real.tan_eq_sin_div_cos]
    have hne:1+(Real.sin (θ/2)/Real.cos (θ/2))^2≠0:=by positivity
    field_simp [hc,hne]
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  rw [show d+d=2*d by omega,pow_mul,h]

theorem majoranaRotationFactor_unitary (θ:ℝ) (j:Fin (d+d)) :
    star (majoranaRotationFactor θ j)*majoranaRotationFactor θ j=1 := by
  let x:ℂ:=Real.cos (θ/2)
  let y:ℂ:=Real.sin (θ/2)
  let A:=majoranaD j
  have hx:star x=x:=Complex.conj_ofReal _
  have hy:star y=y:=Complex.conj_ofReal _
  have hs:x*x+y*y=1:=by
    dsimp only [x,y]
    exact_mod_cast (show Real.cos (θ/2)*Real.cos (θ/2)+Real.sin (θ/2)*Real.sin (θ/2)=1 by
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)])
  change star (x • 1+y • A)*(x • 1+y • A)=_
  rw [star_add,star_smul,star_smul,star_one,hx,hy,show star A= -A from majoranaD_star j]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,neg_mul,
    show A*A= -1 from majoranaD_sq j]
  calc
    _ = (x*x+y*y) • (1:MajoranaOp (d+d)) := by module
    _ = _ := by rw [hs,one_smul]

theorem majoranaRotationProduct_unitary (θ:ℝ) (s:Finset (Fin (d+d))) :
    star (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s)*
    commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s=1 := by
  induction s using Finset.induction_on with
  | empty =>
    have h:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h,star_one,mul_one]
  | insert j s hj ih =>
    rw [commutingProduct_insert _ _ _ _ hj,star_mul]
    let B:=commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s
    let A:=majoranaRotationFactor θ j
    change star B*star A*(A*B)=1
    calc
      _ = star B*(star A*A)*B:=by noncomm_ring
      _ = _ := by rw [show star A*A=1 from majoranaRotationFactor_unitary θ j,mul_one,ih]

theorem majoranaRotationReturn_le_one (f:Reused.Fk (Fin d)) (hf:‖f‖=1) (θ:ℝ) :
    majoranaRotationReturn f θ≤1 := by
  let X:=blockTensor f f
  let A:=commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (Finset.univ:Finset (Fin (d+d)))
  have hX:‖X‖=1:=by
    have h:=blockTensor_norm_sq f f
    rw [hf] at h
    nlinarith [norm_nonneg X,show ‖X‖^2=1^2 by simpa only [one_pow,one_mul] using h]
  have hA:‖A X‖=1:=by
    have he:⟪A X,A X⟫_ℂ=⟪X,X⟫_ℂ:=by
      rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,← mul_apply_eq_comp,
        show star A*A=1 from majoranaRotationProduct_unitary θ _,one_apply_eq_self]
    have hr:=congrArg Complex.re he
    rw [show (⟪A X,A X⟫_ℂ).re=‖A X‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,show (⟪X,X⟫_ℂ).re=‖X‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,hX] at hr
    nlinarith [norm_nonneg (A X)]
  change (⟪X,A X⟫_ℂ).re≤1
  calc
    _ ≤ ‖⟪X,A X⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖X‖*‖A X‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hX,hA,mul_one]

theorem majoranaRotationReturn_pos (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hn:‖f‖=1)
    (θ:ℝ) (hθ:0≤θ) (hθπ:θ≤Real.pi/2) : 0<majoranaRotationReturn f θ := by
  have ht:0≤Real.tan (θ/2):=Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have hm:1≤majoranaMomentPoly f (Real.tan (θ/2)):=by
    unfold majoranaMomentPoly
    calc
      _ = majoranaMoment f ∅ ^2 * Real.tan (θ/2) ^ (∅:Finset (Fin (d+d))).card := by rw [majoranaMoment_empty,hn]; simp
      _ ≤ _ := Finset.single_le_sum (fun S _=>mul_nonneg (sq_nonneg _) (pow_nonneg ht _)) (Finset.mem_univ _)
  rw [majoranaRotationReturn_formula f hf θ hθ hθπ]
  exact mul_pos (pow_pos (inv_pos.mpr (by positivity)) _) (by linarith)

end
end YangEvenCuts
