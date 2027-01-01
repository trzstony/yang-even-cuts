import YangEvenCuts.InverseMatrixEnergy
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 400000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def inverseProductDelta (i:ι):EuclideanSpace ℂ ι:=
  WithLp.toLp 2 (fun j=>if j=i then 1 else 0)

theorem inverseProductDelta_norm (i:ι):‖inverseProductDelta i‖=1:=by
  have h:‖inverseProductDelta i‖^2=1:=by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ j:ι,‖(if j=i then (1:ℂ) else 0)‖^2)=1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  nlinarith [norm_nonneg (inverseProductDelta i)]

theorem inverseProduct_phase (y:EuclideanSpace ℂ ι) (hy:‖y‖=1) (i:ι) (hi:y i≠0):
    ∃ ζ:ℂ,‖ζ‖=1 ∧ ‖y-ζ • inverseProductDelta i‖^2≤2*(1-‖y i‖^2):=by
  let ζ:=y i/(‖y i‖:ℂ)
  have hn:0<‖y i‖:=norm_pos_iff.mpr hi
  have hζ:‖ζ‖=1:=by unfold ζ; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']
  have hprod:star ζ*y i=(‖y i‖:ℂ):=by
    unfold ζ
    rw [star_div₀,show star (‖y i‖:ℂ)=(‖y i‖:ℂ) from Complex.conj_ofReal _,div_mul_eq_mul_div]
    change (starRingEnd ℂ) (y i)*y i/(‖y i‖:ℂ)=_
    rw [Complex.conj_mul']
    field_simp [show (‖y i‖:ℂ)≠0 by exact_mod_cast hn.ne']
    <;> ring
  have hδ:⟪ζ • inverseProductDelta i,y⟫_ℂ=(‖y i‖:ℂ):=by
    rw [inner_smul_left,PiLp.inner_apply]
    simp only [inverseProductDelta,WithLp.ofLp_toLp,RCLike.inner_apply]
    rw [Finset.sum_eq_single i]
    · simpa using hprod
    · intro j _ hj
      simp [hj]
    · simp
  have hreal:RCLike.re ⟪y,ζ • inverseProductDelta i⟫_ℂ=‖y i‖:=by
    rw [inner_re_symm]
    rw [hδ]
    exact Complex.ofReal_re _
  have hz:‖ζ • inverseProductDelta i‖=1:=by rw [norm_smul,hζ,inverseProductDelta_norm,mul_one]
  have htop:‖y i‖≤1:=by
    have hh:‖y i‖^2≤∑ j:ι,‖y j‖^2:=Finset.single_le_sum (fun j _=>sq_nonneg (‖y j‖)) (Finset.mem_univ i)
    rw [←EuclideanSpace.norm_sq_eq,hy,one_pow] at hh
    exact le_of_sq_le_sq (by simpa using hh) zero_le_one
  refine ⟨ζ,hζ,?_⟩
  rw [norm_sub_sq (𝕜:=ℂ),hy,hz,hreal]
  nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr htop)]

end YangEvenCuts
