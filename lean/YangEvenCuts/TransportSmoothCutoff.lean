import YangEvenCuts.TransportFourierCost
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
namespace YangEvenCuts
open MeasureTheory
open scoped FourierTransform ContDiff
open FourierTransform

theorem transportCost_line_integral (f g:ℝ→ℂ) (hg:Integrable g volume)
    (hfg:∀ x,f x=∫ u:ℝ,g u*Complex.exp (Complex.I*((2*Real.pi*u*x:ℝ):ℂ)))
    (a b:ℝ) (S:Set (ℝ × ℝ)):
    TransportFourierCost S (fun p=>f (a*p.1+b*p.2)) (∫ u:ℝ,‖g u‖):=by
  refine transportCost_param volume g (fun u:ℝ=>(2*Real.pi*u*a,2*Real.pi*u*b))
    (by fun_prop) hg S _ ?_
  intro p _
  rw [hfg]
  apply integral_congr_ae
  filter_upwards with u
  unfold transportCharacter
  congr 2
  push_cast
  ring

theorem transportInverseReal (g:ℝ→ℂ) (x:ℝ):
    (𝓕⁻ g) x=∫ u:ℝ,g u*Complex.exp (Complex.I*((2*Real.pi*u*x:ℝ):ℂ)):=by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with u
  rw [Real.inner_apply,smul_eq_mul]
  have he:((↑(2*Real.pi*(u*x):ℝ):ℂ)*Complex.I)=
    Complex.I*((↑(2*Real.pi*u*x)):ℂ):=by push_cast; ring
  rw [he,mul_comm]

attribute [local irreducible] SchwartzMap.fourierTransformCLM in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem transportSchwartz_inverse (f:SchwartzMap ℝ ℂ) (x:ℝ):
    f x=∫ u:ℝ,(𝓕 f) u*Complex.exp (Complex.I*((2*Real.pi*u*x:ℝ):ℂ)):=by
  have h:𝓕⁻ (𝓕 f)=f:=fourierInv_fourier_eq f
  have h' := congrArg (fun g:SchwartzMap ℝ ℂ=>g x) h
  rw [SchwartzMap.fourierInv_coe,transportInverseReal] at h'
  exact h'.symm

attribute [local irreducible] TransportFourierCost SchwartzMap.fourierTransformCLM in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem transportCost_schwartz_line (f:SchwartzMap ℝ ℂ) (a b:ℝ) (S:Set (ℝ × ℝ)):
    TransportFourierCost S (fun p=>f (a*p.1+b*p.2)) (∫ u:ℝ,‖(𝓕 f) u‖):=by
  let g:SchwartzMap ℝ ℂ:=𝓕 f
  have hg:Integrable (fun u:ℝ=>g u) volume:=g.integrable
  have hfg (x:ℝ):f x=∫ u:ℝ,g u*Complex.exp (Complex.I*((2*Real.pi*u*x:ℝ):ℂ)):=transportSchwartz_inverse f x
  change TransportFourierCost S (fun p=>f (a*p.1+b*p.2)) (∫ u:ℝ,‖g u‖)
  exact @transportCost_line_integral (fun x=>f x) (fun x=>g x) hg hfg a b S

noncomputable def transportBump:ContDiffBump (0:ℝ):=⟨3,4,by norm_num,by norm_num⟩
theorem transportBump_one (x:ℝ) (hx:|x|≤3):transportBump x=1:=by
  apply transportBump.one_of_mem_closedBall
  simpa [transportBump,Metric.mem_closedBall,Real.dist_eq] using hx

noncomputable def transportCutoff (f:ℝ→ℂ) (hf:ContDiff ℝ ∞ f):SchwartzMap ℝ ℂ:=by
  let g:ℝ→ℂ:=fun x=>(transportBump x:ℂ)*f x
  have hb:HasCompactSupport (fun x:ℝ=>(transportBump x:ℂ)):=
    HasCompactSupport.comp_left transportBump.hasCompactSupport Complex.ofReal_zero
  have hg:HasCompactSupport g:=hb.mul_right
  have hsm:ContDiff ℝ ∞ g:=(Complex.ofRealCLM.contDiff.comp transportBump.contDiff).mul hf
  exact hg.toSchwartzMap hsm

theorem transportCutoff_apply (f:ℝ→ℂ) (hf:ContDiff ℝ ∞ f) (x:ℝ) (hx:|x|≤3):
    transportCutoff f hf x=f x:=by
  change (transportBump x:ℂ)*f x=f x
  rw [transportBump_one x hx,Complex.ofReal_one,one_mul]

noncomputable def transportLinearCutoff:SchwartzMap ℝ ℂ :=
  transportCutoff (fun x:ℝ=>(x:ℂ)) Complex.ofRealCLM.contDiff

theorem transportLinearCutoff_apply (x:ℝ) (hx:|x|≤3):transportLinearCutoff x=(x:ℂ):=
  transportCutoff_apply (fun x:ℝ=>(x:ℂ)) Complex.ofRealCLM.contDiff x hx

noncomputable def transportLinearCost:ℝ:=∫ u:ℝ,‖(𝓕 transportLinearCutoff) u‖

theorem transportLinearCost_nonneg:0≤transportLinearCost:=integral_nonneg (fun _=>norm_nonneg _)

theorem transportCost_coord_small_first (S:Set (ℝ × ℝ)) (eps:ℝ) (he:0<eps)
    (hS:∀ p∈S,|p.1|≤2*eps):
    TransportFourierCost S (fun p=>(p.1:ℂ)) (eps*transportLinearCost):=by
  have hh:=transportCost_schwartz_line transportLinearCutoff eps⁻¹ 0 S
  have hs:=transportCost_scale hh (eps:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hs
  apply transportCost_congr hs
  intro p hp
  have hbound:|eps⁻¹*p.1+0*p.2|≤3:=by
    rw [zero_mul,add_zero,abs_mul,abs_of_pos (inv_pos.2 he),←div_eq_inv_mul]
    apply (div_le_iff₀ he).2
    linarith [hS p hp]
  rw [transportLinearCutoff_apply _ hbound]
  push_cast
  field_simp [show (eps:ℂ)≠0 by exact_mod_cast he.ne'] <;> ring

theorem transportCost_coord_small_second (S:Set (ℝ × ℝ)) (eps:ℝ) (he:0<eps)
    (hS:∀ p∈S,|p.2|≤2*eps):
    TransportFourierCost S (fun p=>(p.2:ℂ)) (eps*transportLinearCost):=by
  have hh:=transportCost_schwartz_line transportLinearCutoff 0 eps⁻¹ S
  have hs:=transportCost_scale hh (eps:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hs
  apply transportCost_congr hs
  intro p hp
  have hbound:|0*p.1+eps⁻¹*p.2|≤3:=by
    rw [zero_mul,zero_add,abs_mul,abs_of_pos (inv_pos.2 he),←div_eq_inv_mul]
    apply (div_le_iff₀ he).2
    linarith [hS p hp]
  rw [transportLinearCutoff_apply _ hbound]
  push_cast
  field_simp [show (eps:ℂ)≠0 by exact_mod_cast he.ne'] <;> ring
end YangEvenCuts
