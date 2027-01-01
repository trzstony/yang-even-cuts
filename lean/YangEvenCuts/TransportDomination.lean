import YangEvenCuts.MajoranaPowerJensen
import YangEvenCuts.GradeSpectralInvariant
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def transportQuad (F:EndOp E) (x:E):ℝ:=(Inner.inner ℂ x (F x)).re

theorem transportQuad_add (F G:EndOp E) (x:E) :
    transportQuad (F+G) x=transportQuad F x+transportQuad G x := by
  unfold transportQuad; rw [LinearMap.add_apply,inner_add_right,Complex.add_re]
theorem transportQuad_sub (F G:EndOp E) (x:E) :
    transportQuad (F-G) x=transportQuad F x-transportQuad G x := by
  unfold transportQuad; rw [LinearMap.sub_apply,inner_sub_right,Complex.sub_re]
theorem transportQuad_real_smul (c:ℝ) (F:EndOp E) (x:E) :
    transportQuad ((c:ℂ) • F) x=c*transportQuad F x := by
  unfold transportQuad
  rw [LinearMap.smul_apply,inner_smul_right,Complex.mul_re]
  simp

theorem transport_positive_norm_sq (F:EndOp E) (hF:F.IsSymmetric) (M:ℝ)
    (hpos:∀ x,0≤transportQuad F x) (hcap:∀ x,transportQuad F x≤M*‖x‖^2) (x:E) :
    ‖F x‖^2≤M*transportQuad F x := by
  let b:=hF.eigenvectorBasis rfl
  let v:=hF.eigenvalues rfl
  have he (i:Fin (Module.finrank ℂ E)):transportQuad F (b i)=v i:=by
    unfold transportQuad
    rw [hF.apply_eigenvectorBasis rfl i,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
    simp [v]
  have hv (i:Fin (Module.finrank ℂ E)):0≤v i ∧ v i≤M:=by
    have h₁:=hpos (b i)
    have h₂:=hcap (b i)
    rw [he] at h₁ h₂
    rw [b.orthonormal.norm_eq_one,one_pow,mul_one] at h₂
    exact ⟨h₁,h₂⟩
  have hsq:‖F x‖^2=(Inner.inner ℂ x ((F^2) x)).re:=by
    rw [show F^2=F*F by rw [pow_two],mul_apply_eq_comp,←hF x (F x)]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  rw [hsq,symmetric_power_quadratic F hF x 2]
  have hq:=symmetric_power_quadratic F hF x 1
  simp only [pow_one] at hq
  change transportQuad F x=∑ i,v i*‖b.repr x i‖^2 at hq
  rw [hq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp:=mul_le_mul_of_nonneg_right (hv i).2 (hv i).1
  exact (by simpa [pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hp (sq_nonneg ‖b.repr x i‖))

theorem transport_domination (H D:EndOp E) (hH:H.IsSymmetric) (hD:D.IsSymmetric)
    (C M:ℝ) (hC:0≤C) (hM:0≤M)
    (hpos:∀ x,0≤transportQuad D x)
    (hcap:∀ x,transportQuad D x≤M*‖x‖^2)
    (hd:∀ x, |transportQuad H x|≤C*transportQuad D x) (x:E) :
    ‖H x‖^2≤2*C^2*M*transportQuad D x := by
  let P:EndOp E:=(C:ℂ) • D+H
  let Q:EndOp E:=(C:ℂ) • D-H
  have hP:P.IsSymmetric:=by
    intro x y
    simp only [P,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.star_def,Complex.conj_ofReal]
    rw [hD x y,hH x y]
  have hQ:Q.IsSymmetric:=by
    intro x y
    simp only [Q,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.star_def,Complex.conj_ofReal]
    rw [hD x y,hH x y]
  have hp (v:E):transportQuad P v=C*transportQuad D v+transportQuad H v:=by unfold P; rw [transportQuad_add,transportQuad_real_smul]
  have hq (v:E):transportQuad Q v=C*transportQuad D v-transportQuad H v:=by unfold Q; rw [transportQuad_sub,transportQuad_real_smul]
  have hposP (v:E):0≤transportQuad P v:=by rw [hp]; linarith only [(abs_le.mp (hd v)).1]
  have hposQ (v:E):0≤transportQuad Q v:=by rw [hq]; linarith only [(abs_le.mp (hd v)).2]
  have hcapP (v:E):transportQuad P v≤(2*C*M)*‖v‖^2:=by
    rw [hp]; nlinarith only [(abs_le.mp (hd v)).2,mul_le_mul_of_nonneg_left (hcap v) hC]
  have hcapQ (v:E):transportQuad Q v≤(2*C*M)*‖v‖^2:=by
    rw [hq]; nlinarith only [(abs_le.mp (hd v)).1,mul_le_mul_of_nonneg_left (hcap v) hC]
  have hNP:=transport_positive_norm_sq P hP _ hposP hcapP x
  have hNQ:=transport_positive_norm_sq Q hQ _ hposQ hcapQ x
  rw [hp] at hNP
  rw [hq] at hNQ
  have hdiff:P x-Q x=(2:ℂ) • H x:=by simp only [P,Q,LinearMap.add_apply,LinearMap.sub_apply]; module
  have hnorm:2*‖H x‖≤‖P x‖+‖Q x‖:=by
    have h:=norm_sub_le (P x) (Q x)
    rw [hdiff,norm_smul] at h
    simpa using h
  have hpow:=pow_le_pow_left₀ (by positivity : 0≤2*‖H x‖) hnorm 2
  nlinarith only [hNP,hNQ,hpow,sq_nonneg (‖P x‖-‖Q x‖)]
end
end YangEvenCuts
