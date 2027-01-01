import YangEvenCuts.InverseHFactor
import YangEvenCuts.TransportWeightedY
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseH_norm_sq (w:ℝ) (f:Reused.Fk (Fin d)) (e:ℕ) (hf:InverseFixedParity e f):
    ‖inverseH (dilationG w)⁻¹ (w/dilationG w) f‖^2≤‖f‖^4:=by
  let x:=rotationGauge d (tensorVec f f)
  have hxn:‖x‖^2=‖f‖^4:=by
    have h:=rotationGauge_inner (tensorVec f f) (tensorVec f f)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    have he:‖x‖^2=‖tensorVec f f‖^2:=by exact_mod_cast h
    rw [he,tensorVec_norm_sq]; ring
  have h:=norm_inner_le_norm (𝕜:=ℂ) x (exchangeRotationWeighted (fun _=>w) Finset.univ x)
  rw [exchangeRotationWeighted_norm,←sq,hxn] at h
  unfold x at h
  rw [←inverse_mixed_return_copy _ f f e hf,←inverseH_inner,
    inner_self_eq_norm_sq_to_K,norm_pow] at h
  change ‖((‖inverseH (dilationG w)⁻¹ (w/dilationG w) f‖:ℝ):ℂ)‖^2≤‖f‖^4 at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
  exact h

theorem inverseH_real_return (w:ℝ) (f:Reused.Fk (Fin d)) (e:ℕ) (hf:InverseFixedParity e f):
    ⟪blockTensor f f,physicalRotationWeighted (fun _=>w) Finset.univ (blockTensor f f)⟫_ℂ=
      ((‖inverseH (dilationG w)⁻¹ (w/dilationG w) f‖^2:ℝ):ℂ):=by
  rw [←inverseH_physical_return w f f e hf,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

noncomputable def inverseL {n:ℕ} (u v:ℝ) (x y:PlaneFock n):ℝ:=
  ‖wedgeFock (fockD (fun _=>weightedA u v) x) (fockD (fun _=>weightedB u v) y)‖/(dilationG u)^n

theorem inverseL_nonneg {n:ℕ} (u v:ℝ) (x y:PlaneFock n): 0 ≤ inverseL u v x y:=by
  unfold inverseL
  exact div_nonneg (norm_nonneg _) (by positivity [dilationG_pos u])

theorem inverseL_squared {n:ℕ} (u v:ℝ) (hu:0<u) (hv:0<v) (x y:PlaneFock n)
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y):
    ((inverseL u v x y)^2:ℝ)=
      (⟪copyRot (fun _=>u) Finset.univ (inverseH (dilationG (dilationXi u v))⁻¹
          (dilationXi u v/dilationG (dilationXi u v)) x),
        inverseRowSign (inverseH (dilationG v)⁻¹ (v/dilationG v) y)⟫_ℂ).re:=by
  have h:=inverse_signed_factorization (fun (_:Fin (2*n))=>u) (fun _=>v) x y
    (fun _=>hu) (fun _=>hv) hx hy
  rw [inverseH_conj_vec,inverseContraction_neg_H v y hy,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    inner_smul_left,map_pow,Complex.conj_ofReal] at h
  have h' := congrArg Complex.re h
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h'
  unfold inverseL
  rw [div_pow,←pow_mul]
  rw [show n*2=2*n by omega]
  apply (div_eq_iff (by positivity [dilationG_pos u])).2
  simpa only [mul_comm] using h'

theorem inverseL_four_le_return {n:ℕ} (u v:ℝ) (hu:0<u) (hv:0<v) (x y:PlaneFock n)
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y) (hnx:‖x‖≤1):
    (inverseL u v x y)^4≤‖inverseH (dilationG v)⁻¹ (v/dilationG v) y‖^2:=by
  let Hx:=inverseH (dilationG (dilationXi u v))⁻¹ (dilationXi u v/dilationG (dilationXi u v)) x
  let Hy:=inverseH (dilationG v)⁻¹ (v/dilationG v) y
  have hHx:‖Hx‖≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (inverseH_norm_sq (dilationXi u v) x 0 hx).trans (by simpa using pow_le_pow_left₀ (norm_nonneg _) hnx 4)
  have H:=inverseL_squared u v hu hv x y hx hy
  have hb:(inverseL u v x y)^2≤‖Hy‖:=by
    rw [H]
    change _≤‖Hy‖
    apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    rw [copyRot_norm,inverseRowSign_norm]
    exact (mul_le_mul_of_nonneg_right hHx (norm_nonneg _)).trans_eq (one_mul _)
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hb 2

theorem inverseL_stability {n:ℕ} (u v:ℝ) (hu:0<u) (hv:0<v) (x y z:PlaneFock n)
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y) (hz:InverseFixedParity 0 z) (hnx:‖x‖≤1):
    |(inverseL u v x y)^2-(inverseL u v x z)^2|≤
      ‖inverseH (dilationG v)⁻¹ (v/dilationG v) y-inverseH (dilationG v)⁻¹ (v/dilationG v) z‖:=by
  let Hx:=inverseH (dilationG (dilationXi u v))⁻¹ (dilationXi u v/dilationG (dilationXi u v)) x
  let Hy:=inverseH (dilationG v)⁻¹ (v/dilationG v) y
  let Hz:=inverseH (dilationG v)⁻¹ (v/dilationG v) z
  have hHx:‖Hx‖≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (inverseH_norm_sq (dilationXi u v) x 0 hx).trans (by simpa using pow_le_pow_left₀ (norm_nonneg _) hnx 4)
  rw [inverseL_squared u v hu hv x y hx hy,inverseL_squared u v hu hv x z hx hz,←Complex.sub_re,←inner_sub_right]
  change |(⟪copyRot (fun _=>u) Finset.univ Hx,inverseRowSign Hy-inverseRowSign Hz⟫_ℂ).re|≤‖Hy-Hz‖
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  rw [copyRot_norm,inverseRowSign_sub,inverseRowSign_norm]
  exact (mul_le_mul_of_nonneg_right hHx (norm_nonneg _)).trans_eq (one_mul _)
end YangEvenCuts
