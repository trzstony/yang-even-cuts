import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
namespace YangEvenCuts
open scoped BigOperators
open MeasureTheory

-- Fourier representations on the finite set of spectral arguments. Densities
-- with respect to finite positive measures include the polar decomposition of
-- complex measures; the bound here uses precisely the L1 cost of the density.
noncomputable def transportCharacter (u v:ℝ × ℝ):ℂ :=
  Complex.exp (Complex.I * ((u.1*v.1+u.2*v.2:ℝ):ℂ))

theorem transportCharacter_norm (u v:ℝ × ℝ):‖transportCharacter u v‖=1:=by
  unfold transportCharacter
  rw [Complex.norm_exp]
  simp

theorem transportCharacter_continuous (v:ℝ × ℝ):Continuous (fun u=>transportCharacter u v):=by
  unfold transportCharacter
  fun_prop

theorem transportCharacter_add (u u' v:ℝ × ℝ):
    transportCharacter (u+u') v = transportCharacter u v*transportCharacter u' v:=by
  unfold transportCharacter
  rw [←Complex.exp_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add,Complex.ofReal_add,Complex.ofReal_mul]
  ring

section
variable {ι:Type*} [Fintype ι]

noncomputable def transportFunctional (C:ι→ℂ) (v:ι→ℝ × ℝ) (f:ℝ × ℝ→ℂ):ℂ :=
  ∑ i,C i*f (v i)

theorem transportFunctional_add (C:ι→ℂ) (v:ι→ℝ × ℝ) (f g:ℝ × ℝ→ℂ):
    transportFunctional C v (fun x=>f x+g x)=transportFunctional C v f+transportFunctional C v g:=by
  simp [transportFunctional,mul_add,Finset.sum_add_distrib]

theorem transportFunctional_mul_const (C:ι→ℂ) (v:ι→ℝ × ℝ) (f:ℝ × ℝ→ℂ) (c:ℂ):
    transportFunctional C v (fun x=>c*f x)=c*transportFunctional C v f:=by
  simp only [transportFunctional,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem transportFunctional_repr (C:ι→ℂ) (v:ι→ℝ × ℝ) (f:ℝ × ℝ→ℂ)
    (μ:Measure (ℝ × ℝ)) (g:ℝ × ℝ→ℂ) (hg:Integrable g μ)
    (hf:∀ i,f (v i)=∫ u, g u*transportCharacter u (v i) ∂μ):
    transportFunctional C v f=∫ u,g u*transportFunctional C v (transportCharacter u) ∂μ:=by
  classical
  have hi (i:ι):Integrable (fun u=>g u*transportCharacter u (v i)) μ:=by
    apply hg.norm.mono' (hg.aestronglyMeasurable.mul (transportCharacter_continuous (v i)).aestronglyMeasurable)
    filter_upwards with u
    change ‖g u*transportCharacter u (v i)‖≤‖g u‖
    rw [norm_mul,transportCharacter_norm,mul_one]
  unfold transportFunctional
  simp only [hf,←integral_const_mul]
  rw [←integral_finsetSum _ (fun i _=>(hi i).const_mul (C i))]
  apply integral_congr_ae
  filter_upwards with u
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem transportFunctional_fourier_bound (C:ι→ℂ) (v:ι→ℝ × ℝ) (f:ℝ × ℝ→ℂ)
    (μ:Measure (ℝ × ℝ)) (g:ℝ × ℝ→ℂ) (hg:Integrable g μ)
    (hf:∀ i,f (v i)=∫ u,g u*transportCharacter u (v i) ∂μ)
    (ρ:ℝ) (hρ:0≤ρ) (h:∀ u,‖transportFunctional C v (transportCharacter u)‖≤ρ):
    ‖transportFunctional C v f‖≤ρ*(∫ u,‖g u‖ ∂μ):=by
  rw [transportFunctional_repr C v f μ g hg hf]
  have hm:Integrable (fun u=>ρ*‖g u‖) μ:=hg.norm.const_mul ρ
  calc
    _≤∫ u, ‖g u*transportFunctional C v (transportCharacter u)‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫ u, ρ*‖g u‖ ∂μ:=by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _=>norm_nonneg _)
      · exact hm
      · filter_upwards with u
        rw [norm_mul,mul_comm ρ]
        exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)
    _=_:=integral_const_mul _ _

end
end YangEvenCuts
