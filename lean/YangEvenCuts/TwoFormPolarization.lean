import YangEvenCuts.TwoFormCommutator
import YangEvenCuts.PolarizedBound
import YangEvenCuts.GramRayleigh

/-! The mixed commutator for the actual two-form contraction. -/
namespace YangEvenCuts
open scoped BigOperators Matrix

theorem skewOfForm_add {d:ℕ} (v w:Form d 2) :
    skewOfForm (v+w)=skewOfForm v+skewOfForm w := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [skewOfForm,h]
  · subst j; simp [skewOfForm]
  · simp [skewOfForm,h,h.not_gt,add_comm]

theorem twoFormLower_add {n:ℕ} (v w:Form (2*n) 2) :
    twoFormLower (v+w)=twoFormLower v+twoFormLower w := by
  unfold twoFormLower
  rw [skewOfForm_add]
  simp only [Matrix.add_apply,star_add,add_smul,Finset.sum_add_distrib,smul_add]

theorem twoFormLower_smul {n:ℕ} (v:Form (2*n) 2) (a:ℂ) :
    twoFormLower (a • v)=star a • twoFormLower v := by
  unfold twoFormLower
  rw [show a • v = fun I => a*v I by rfl,skewOfForm_smul]
  simp only [Matrix.smul_apply,smul_eq_mul,star_mul,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  congr 1
  ring

theorem twoFormLower_zero {n:ℕ} : twoFormLower (0:Form (2*n) 2)=0 := by
  have h := twoFormLower_smul (0:Form (2*n) 2) 0
  simpa using h

theorem twoFormLower_sub {n:ℕ} (v w:Form (2*n) 2) :
    twoFormLower (v-w)=twoFormLower v-twoFormLower w := by
  rw [sub_eq_add_neg,twoFormLower_add,← neg_one_smul ℂ w,twoFormLower_smul]
  simp [sub_eq_add_neg]

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem opComm_add_left (a b c:R) : opComm (a+b) c=opComm a c+opComm b c := by
  unfold opComm; noncomm_ring
theorem opComm_add_right_pol (a b c:R) : opComm a (b+c)=opComm a b+opComm a c := by
  unfold opComm; noncomm_ring
theorem opComm_sub_left (a b c:R) : opComm (a-b) c=opComm a c-opComm b c := by
  unfold opComm; noncomm_ring
theorem opComm_sub_right (a b c:R) : opComm a (b-c)=opComm a b-opComm a c := by
  unfold opComm; noncomm_ring
theorem opComm_smul_left (a:ℂ) (b c:R) : opComm (a • b) c=a • opComm b c := by
  unfold opComm; rw [smul_mul_assoc,mul_smul_comm,smul_sub]
theorem opComm_smul_right (a:ℂ) (b c:R) : opComm b (a • c)=a • opComm b c := by
  unfold opComm; rw [smul_mul_assoc,mul_smul_comm,smul_sub]

end

noncomputable def mixedTwoComm {n:ℕ} (v w:Form (2*n) 2) : FockOp n :=
    opComm (twoFormLower v) (star (twoFormLower w))

theorem mixedTwoComm_scale {n:ℕ} (v w:Form (2*n) 2) (a b:ℂ) :
    mixedTwoComm (a • v) (b • w)=(star a*b) • mixedTwoComm v w := by
  unfold mixedTwoComm
  rw [twoFormLower_smul,twoFormLower_smul,star_smul,star_star,opComm_smul_left,
    opComm_smul_right,smul_smul]

theorem mixedTwoComm_pol {n:ℕ} (v w:Form (2*n) 2) :
    (4:ℂ) • mixedTwoComm v w =
    mixedTwoComm (v+w) (v+w)-mixedTwoComm (v-w) (v-w)-
      Complex.I • (mixedTwoComm (v+Complex.I • w) (v+Complex.I • w)-
         mixedTwoComm (v-Complex.I • w) (v-Complex.I • w)) := by
  unfold mixedTwoComm
  simp only [twoFormLower_add,twoFormLower_sub,twoFormLower_smul,star_add,star_sub,star_smul,
    star_star,star_neg,Complex.star_def,Complex.conj_I,opComm_add_left,opComm_add_right_pol,
    opComm_sub_left,opComm_sub_right,opComm_smul_left,opComm_smul_right]
  simp only [smul_smul,Complex.I_mul_I,neg_smul,smul_neg]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem mixedTwoComm_diag {n:ℕ} (v:Form (2*n) 2) (x:PlaneFock n) :
    ‖mixedTwoComm v v x‖≤normSq v*‖x‖ := by
  by_cases hv:normSq v=0
  · have he : v=0 := funext ((normSq_eq_zero_iff v).mp hv)
    rw [he,mixedTwoComm,twoFormLower_zero,star_zero]
    simp [opComm,normSq]
  · have hp : 0<normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
    let a := Real.sqrt (normSq v)
    have ha : 0<a := Real.sqrt_pos.mpr hp
    have hve : (a:ℂ) • normForm v=v := by
      funext I
      change (a:ℂ)*(((a⁻¹:ℝ):ℂ)*v I)=v I
      rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
    have h := twoFormLower_commutator_bound (normForm v) (normForm_unit v hp) x
    have hs : mixedTwoComm v v=((normSq v:ℝ):ℂ) • mixedTwoComm (normForm v) (normForm v) := by
      calc
        _ = mixedTwoComm ((a:ℂ) • normForm v) ((a:ℂ) • normForm v) := by rw [hve]
        _ = _ := by
          rw [mixedTwoComm_scale,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,show a*a=normSq v from Real.mul_self_sqrt hp.le]
    rw [hs,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left h hp.le

/-- The exact polarized commutator bound for arbitrary two-forms. -/
theorem mixedTwoComm_bound {n:ℕ} (v w:Form (2*n) 2) (x:PlaneFock n) :
    ‖mixedTwoComm v w x‖≤2*Real.sqrt (normSq v)*Real.sqrt (normSq w)*‖x‖ := by
  let B : EuclideanSpace ℂ (DetIndex (2*n) 2) → EuclideanSpace ℂ (DetIndex (2*n) 2) → PlaneFock n :=
    fun a b => mixedTwoComm (WithLp.ofLp a) (WithLp.ofLp b) x
  have hd (a:EuclideanSpace ℂ (DetIndex (2*n) 2)) : ‖B a a‖≤‖x‖*‖a‖^2 := by
    have hh : ‖a‖^2=normSq (WithLp.ofLp a) := EuclideanSpace.norm_sq_eq a
    rw [hh]
    change ‖mixedTwoComm (WithLp.ofLp a) (WithLp.ofLp a) x‖≤‖x‖*normSq (WithLp.ofLp a)
    exact (mixedTwoComm_diag (WithLp.ofLp a) x).trans (by ring_nf; exact le_rfl)
  have hp (a b:EuclideanSpace ℂ (DetIndex (2*n) 2)) : (4:ℂ) • B a b =
      B (a+b) (a+b)-B (a-b) (a-b)-
      Complex.I • (B (a+Complex.I • b) (a+Complex.I • b)-B (a-Complex.I • b) (a-Complex.I • b)) := by
    have h := congrArg (fun M:FockOp n => M x) (mixedTwoComm_pol (WithLp.ofLp a) (WithLp.ofLp b))
    simpa only [LinearMap.smul_apply,LinearMap.sub_apply,B,WithLp.ofLp_add,WithLp.ofLp_sub,WithLp.ofLp_smul] using h
  have hs (a b:ℝ) (v' w':EuclideanSpace ℂ (DetIndex (2*n) 2)) :
      B ((a:ℂ) • v') ((b:ℂ) • w')=((a*b:ℝ):ℂ) • B v' w' := by
    have h := congrArg (fun M:FockOp n => M x) (mixedTwoComm_scale (WithLp.ofLp v') (WithLp.ofLp w') a b)
    simpa only [LinearMap.smul_apply,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,B,WithLp.ofLp_smul] using h
  have hh := polarization_bound B ‖x‖ (norm_nonneg _) hd hp hs (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  have he (a:Form (2*n) 2) : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (DetIndex (2*n) 2))‖=Real.sqrt (normSq a) := by
    have hh : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (DetIndex (2*n) 2))‖^2=normSq a := EuclideanSpace.norm_sq_eq _
    rw [← hh,Real.sqrt_sq (norm_nonneg _)]
  rw [he,he] at hh
  change ‖mixedTwoComm v w x‖≤_ at hh
  exact hh.trans (by ring_nf; exact le_rfl)

#print axioms mixedTwoComm_bound
end YangEvenCuts
