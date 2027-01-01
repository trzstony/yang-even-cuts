import YangEvenCuts.TransportFourierCost
import YangEvenCuts.TransportGaussianCharacter
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory
open scoped BigOperators
local notation "γ" => gaussianReal 0 1
noncomputable def transportGaussianM (k:ℕ) (z:ℂ):ℂ :=
  ∫ x:ℝ,(x:ℂ)^k*Complex.exp (z*(x:ℂ)) ∂γ

theorem transportGaussianM_zero (z:ℂ):transportGaussianM 0 z=Complex.exp (z^2/2):=by
  unfold transportGaussianM
  simp only [pow_zero,one_mul]
  have h:=complexMGF_id_gaussianReal (μ:=0) (v:=1) z
  simpa [complexMGF] using h

theorem transportGaussianM_hasDeriv (k:ℕ) (z:ℂ):
    HasDerivAt (transportGaussianM k) (transportGaussianM (k+1) z) z:=by
  exact hasDerivAt_integral_pow_mul_exp (X:=id) (μ:=γ) (by simp [integrableExpSet_id_gaussianReal]) k

theorem transportGaussianM_one (z:ℂ):transportGaussianM 1 z=z*Complex.exp (z^2/2):=by
  have he:(fun z:ℂ=>transportGaussianM 0 z)=(fun z:ℂ=>Complex.exp (z^2/2)):=funext transportGaussianM_zero
  have h:HasDerivAt (fun z:ℂ=>z^2/2) z z:=by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;> norm_num [id] <;> ring
  have hh:=h.cexp
  have hm:=transportGaussianM_hasDeriv 0 z
  change HasDerivAt (fun z:ℂ=>transportGaussianM 0 z) (transportGaussianM 1 z) z at hm
  rw [he] at hm
  rw [←hm.deriv,hh.deriv]
  ring

theorem transportGaussianM_two (z:ℂ):transportGaussianM 2 z=(z^2+1)*Complex.exp (z^2/2):=by
  have he:(fun z:ℂ=>transportGaussianM 1 z)=(fun z:ℂ=>z*Complex.exp (z^2/2)):=funext transportGaussianM_one
  have h:HasDerivAt (fun z:ℂ=>z^2/2) z z:=by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;> norm_num [id] <;> ring
  have hh:HasDerivAt (fun z:ℂ=>z*Complex.exp (z^2/2)) _ z:=(hasDerivAt_id z).mul h.cexp
  have hm:=transportGaussianM_hasDeriv 1 z
  change HasDerivAt (fun z:ℂ=>transportGaussianM 1 z) (transportGaussianM 2 z) z at hm
  rw [he] at hm
  rw [←hm.deriv,hh.deriv]
  simp only [id,Pi.pow_apply] <;> ring

theorem transportGaussianM_three (z:ℂ):transportGaussianM 3 z=(z^3+3*z)*Complex.exp (z^2/2):=by
  have he:(fun z:ℂ=>transportGaussianM 2 z)=(fun z:ℂ=>(z^2+1)*Complex.exp (z^2/2)):=funext transportGaussianM_two
  have h:HasDerivAt (fun z:ℂ=>z^2/2) z z:=by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;> norm_num [id] <;> ring
  have hh:HasDerivAt (fun z:ℂ=>(z^2+1)*Complex.exp (z^2/2)) _ z:=(((hasDerivAt_id z).pow 2).add_const 1).mul h.cexp
  have hm:=transportGaussianM_hasDeriv 2 z
  change HasDerivAt (fun z:ℂ=>transportGaussianM 2 z) (transportGaussianM 3 z) z at hm
  rw [he] at hm
  rw [←hm.deriv,hh.deriv]
  simp only [id,Pi.pow_apply] <;> ring

theorem transportGaussian_pow_integrable (k:ℕ):Integrable (fun x:ℝ=>(x:ℂ)^k) γ:=by
  have hm:Integrable (fun x:ℝ=>‖x‖^k) γ:=by
    exact (memLp_id_gaussianReal (μ:=0) (v:=1) (k:NNReal)).integrable_norm_pow'
  apply hm.mono' (by fun_prop)
  filter_upwards with x
  rw [norm_pow,Complex.norm_real]

theorem transportGaussian_phase_pow_integrable (k:ℕ) (a:ℝ):
    Integrable (fun x:ℝ=>(x:ℂ)^k*Complex.exp ((a:ℂ)*Complex.I*(x:ℂ))) γ:=by
  apply (transportGaussian_pow_integrable k).norm.mono' (by fun_prop)
  filter_upwards with x
  rw [norm_mul,Complex.norm_exp]
  simp
noncomputable def transportHermiteWeight (k:Fin 4) (x:ℝ):ℂ :=
  if k=0 then 1 else if k=1 then -Complex.I*(x:ℂ)
  else if k=2 then -((x:ℂ)^2-1) else Complex.I*((x:ℂ)^3-3*(x:ℂ))

theorem transportHermite_integrable (k:Fin 4):Integrable (transportHermiteWeight k) γ:=by
  fin_cases k
  · change Integrable (fun _ : ℝ=>(1:ℂ)) γ
    exact integrable_const _
  · change Integrable (fun x:ℝ=>-Complex.I*(x:ℂ)) γ
    simpa using (transportGaussian_pow_integrable 1).const_mul (-Complex.I)
  · change Integrable (fun x:ℝ=>-((x:ℂ)^2-1)) γ
    exact ((transportGaussian_pow_integrable 2).sub (integrable_const (1:ℂ))).neg
  · change Integrable (fun x:ℝ=>Complex.I*((x:ℂ)^3-3*(x:ℂ))) γ
    simpa using ((transportGaussian_pow_integrable 3).sub ((transportGaussian_pow_integrable 1).const_mul 3)).const_mul Complex.I

theorem transportHermite_character (k:Fin 4) (a:ℝ):
    (∫ x:ℝ,transportHermiteWeight k x*Complex.exp ((a:ℂ)*Complex.I*(x:ℂ)) ∂γ)=
      ((a:ℂ)^k.val)*Complex.exp (-(a:ℂ)^2/2):=by
  let z:ℂ:=(a:ℂ)*Complex.I
  have hh:z^2/2=-(a:ℂ)^2/2:=by unfold z; rw [mul_pow,Complex.I_sq]; ring
  have H₀:Integrable (fun x:ℝ=>Complex.exp (z*(x:ℂ))) γ:=by
    simpa [z] using transportGaussian_phase_pow_integrable 0 a
  have H₁:Integrable (fun x:ℝ=>(x:ℂ)*Complex.exp (z*(x:ℂ))) γ:=by
    simpa [z] using transportGaussian_phase_pow_integrable 1 a
  have H₂:Integrable (fun x:ℝ=>(x:ℂ)^2*Complex.exp (z*(x:ℂ))) γ:=transportGaussian_phase_pow_integrable 2 a
  have H₃:Integrable (fun x:ℝ=>(x:ℂ)^3*Complex.exp (z*(x:ℂ))) γ:=transportGaussian_phase_pow_integrable 3 a
  have h₀:(∫ x:ℝ,Complex.exp (z*(x:ℂ)) ∂γ)=Complex.exp (z^2/2):=by
    simpa [transportGaussianM] using transportGaussianM_zero z
  have h₁:(∫ x:ℝ,(x:ℂ)*Complex.exp (z*(x:ℂ)) ∂γ)=z*Complex.exp (z^2/2):=by
    simpa [transportGaussianM] using transportGaussianM_one z
  have h₂:=transportGaussianM_two z
  have h₃:=transportGaussianM_three z
  unfold transportGaussianM at h₂ h₃
  fin_cases k
  · change (∫ x:ℝ,1*Complex.exp (z*(x:ℂ)) ∂γ)=((a:ℂ)^0)*Complex.exp (-(a:ℂ)^2/2)
    rw [pow_zero,one_mul]; simp only [one_mul,h₀,hh]
  · change (∫ x:ℝ,(-Complex.I*(x:ℂ))*Complex.exp (z*(x:ℂ)) ∂γ)=((a:ℂ)^1)*Complex.exp (-(a:ℂ)^2/2)
    simp_rw [mul_assoc]
    rw [integral_const_mul,h₁,hh,pow_one]
    unfold z
    calc
      _=-(a:ℂ)*Complex.I^2*Complex.exp (-(a:ℂ)^2/2):=by ring
      _=_:=by rw [Complex.I_sq]; ring
  · change (∫ x:ℝ,-((x:ℂ)^2-1)*Complex.exp (z*(x:ℂ)) ∂γ)=((a:ℂ)^2)*Complex.exp (-(a:ℂ)^2/2)
    simp_rw [neg_mul,sub_mul,one_mul]
    rw [integral_neg,integral_sub H₂ H₀,h₂,h₀,hh]
    unfold z
    rw [mul_pow,Complex.I_sq]
    ring
  · change (∫ x:ℝ,(Complex.I*((x:ℂ)^3-3*(x:ℂ)))*Complex.exp (z*(x:ℂ)) ∂γ)=((a:ℂ)^3)*Complex.exp (-(a:ℂ)^2/2)
    simp_rw [mul_assoc,sub_mul]
    rw [integral_const_mul]
    have heq:(fun x:ℝ=>(x:ℂ)^3*Complex.exp (z*(x:ℂ))-3*(x:ℂ)*Complex.exp (z*(x:ℂ)))=
        (fun x:ℝ=>(x:ℂ)^3*Complex.exp (z*(x:ℂ))-3*((x:ℂ)*Complex.exp (z*(x:ℂ)))):=by funext x; ring
    rw [heq,integral_sub H₃ (H₁.const_mul 3),integral_const_mul,h₃,h₁,hh]
    unfold z
    have hi:Complex.I^3= -Complex.I:=by rw [pow_succ,Complex.I_sq]; ring
    rw [mul_pow,hi]
    ring_nf
    rw [Complex.I_sq]
    ring
end YangEvenCuts
