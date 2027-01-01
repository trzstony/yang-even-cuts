import YangEvenCuts.TransportBinomialWeight
import YangEvenCuts.TransportNeighborGrid
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {n:ℕ}

noncomputable def transportYSupport (n b:ℕ) (K:ℝ):Finset ℕ:=by
  classical
  exact (Finset.range (n+1)).filter (fun h=>|(h:ℝ)-(b:ℝ)|≤3*K*Real.sqrt (particleR n b))

noncomputable def transportYComponent (w:Form (2*n) 2) (b h:ℕ) (u:ℝ) (x:PlaneFock n):PlaneFock n:=
  (transportBinomWeight n h ((b:ℝ)/n):ℂ) •
    transportShift (transportP w (particleR n b)) ((h:ℤ)-b)
      (transportPhase (twoFormLower w) (particleR n b) u x)

noncomputable def transportY (w:Form (2*n) 2) (b:ℕ) (K u:ℝ) (x:PlaneFock n):PlaneFock n:=
  ∑ h∈transportYSupport n b K,transportYComponent w b h u x

theorem transportYComponent_grade (w:Form (2*n) 2) (b h:ℕ) (u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x):
    gradeProject (2*n) (2*h) (transportYComponent w b h u x)=transportYComponent w b h u x:=by
  unfold transportYComponent
  rw [map_smul,transport_phase_shift_grade w (particleR n b) u ((h:ℤ)-b) (by omega) x hx]

theorem transportYComponent_norm (w:Form (2*n) 2) (b h:ℕ) (u:ℝ) (x:PlaneFock n) (hx:‖x‖≤1):
    ‖transportYComponent w b h u x‖≤transportBinomWeight n h ((b:ℝ)/n):=by
  unfold transportYComponent
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold transportBinomWeight; positivity)]
  have h:=(@transportShift_contract (PlaneFock n) _ _ _ (transportP w (particleR n b)) ((h:ℤ)-b)
    (transportPhase (twoFormLower w) (particleR n b) u x))
  rw [transportPhase_norm] at h
  exact (mul_le_mul_of_nonneg_left (h.trans hx) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

theorem transport_grade_orthogonal {d k l:ℕ} (x y:Reused.Fk (Fin d))
    (hx:gradeProject d k x=x) (hy:gradeProject d l y=y) (hkl:k≠l):
    ⟪x,y⟫_ℂ=0:=by
  rw [←hx,gradeProject_symm]
  have hzero:gradeProject d k y=0:=by
    ext S
    rw [gradeProject_apply]
    by_cases h:S.card=k
    · rw [if_pos h]
      have hyy:=congrArg (fun z:Reused.Fk (Fin d)=>z S) hy
      rw [gradeProject_apply,if_neg (by omega)] at hyy
      simpa only [PiLp.zero_apply] using hyy.symm
    · rw [if_neg h,PiLp.zero_apply]
  rw [hzero,inner_zero_right]

theorem transportY_norm_sq (w:Form (2*n) 2) (b:ℕ) (K u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x):
    ‖transportY w b K u x‖^2=
      ∑ h∈transportYSupport n b K,‖transportYComponent w b h u x‖^2:=by
  unfold transportY
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ)]
  simp_rw [sum_inner,inner_sum]
  change (∑ h∈transportYSupport n b K,∑ j∈transportYSupport n b K, ⟪transportYComponent w b h u x,transportYComponent w b j u x⟫_ℂ).re=_
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_eq_single h]
  · exact inner_self_eq_norm_sq (𝕜:=ℂ) (transportYComponent w b h u x)
  · intro j hj hne
    exact transport_grade_orthogonal _ _ (transportYComponent_grade w b h u x hx)
      (transportYComponent_grade w b j u x hx) (by omega)
  · exact fun hn=>False.elim (hn hh)
end YangEvenCuts
