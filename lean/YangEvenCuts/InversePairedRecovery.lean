import YangEvenCuts.InversePairedCompact
import YangEvenCuts.InverseVacuumTest
import YangEvenCuts.InverseDampScale
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inversePreserving_adjoint_vacuum (A:InverseCLM n) (hA:A∈inverseOperatorGroup n)
    (hcomm:inverseParityCLM n*A=A*inverseParityCLM n):
    InverseFixedParity 0 (star A (fockDelta ∅)):=by
  let P:=inverseParityCLM n
  obtain ⟨hl,hr⟩:=inverseOperatorGroup_unitary A hA
  have hs:P*star A=star A*P:=by
    calc
      _=(star A*A)*P*star A:=by rw [hl,one_mul]
      _=star A*(A*P)*star A:=by noncomm_ring
      _=star A*(P*A)*star A:=by rw [←hcomm]
      _=star A*P*(A*star A):=by noncomm_ring
      _=_:=by rw [hr,mul_one]
  have he:InverseFixedParity 0 (fockDelta (∅:Finset (Fin (2*n)))):=by
    intro S hS
    rw [fockDelta_apply,if_neg (by intro H; subst S; simp at hS)]
  have hv:(fockParity (2*n)) (fockDelta ∅)=fockDelta ∅:=by simpa using (inverseParityEigen _ 0).1 he
  apply (inverseParityEigen _ _).2
  have H:=congrArg (fun B:InverseCLM n=>B (fockDelta ∅)) hs
  change fockParity (2*n) (star A (fockDelta ∅))=star A (fockParity (2*n) (fockDelta ∅)) at H
  rw [hv] at H
  simpa using H

theorem inversePaired_recovery (f:PlaneFock n) (hn:‖f‖=1) (hf:InverseFixedParity 0 f) (hd:0<n)
    (B θ:ℝ) (hB:0 < B) (hB1:B ≤ 1/2) (hθ:0 < θ) (hπ:θ<Real.pi/2) (ht: -Real.log (Real.cos θ) ≤ 4*B):
    let Δ:=1-inverseP f B
    let σ:=Real.sin θ
    let τ:=Real.cos θ
    ∃ g:PlaneFock n,g∈inversePairedSet n ∧ InverseFixedParity 0 g ∧ ‖g‖=1 ∧
      ‖inverseH σ τ f-inverseH σ τ g‖^2 ≤ 24*Δ:=by
  let Δ:=1-inverseP f B
  let w:=Real.cos θ/Real.sin θ
  let σ:=Real.sin θ
  let τ:=Real.cos θ
  obtain ⟨A,hA,hcomm,hmax⟩:=inverse_preserving_optimizer f hn hf hd B hB hB1
  let g:=star A (fockDelta ∅)
  have hstar:=inverseOperatorGroup_star A hA
  have hg:g∈inverseOrbit (fockDelta ∅):=by
    rw [←inverseOperatorGroup_image]
    exact ⟨star A,hstar,rfl⟩
  have hge:InverseFixedParity 0 g:=inversePreserving_adjoint_vacuum A hA hcomm
  have hgn:‖g‖=1:=(inverseOperatorGroup_norm _ hstar _).trans (norm_fockDelta _)
  have hAf:‖A f‖=1:=(inverseOperatorGroup_norm A hA f).trans hn
  have hAg:A g=fockDelta ∅:=by
    change (A*star A) (fockDelta ∅)=_
    rw [(inverseOperatorGroup_unitary A hA).2,one_apply_eq_self]
  have hp:InverseFixedParity 0 (A f):=by
    apply (inverseParityEigen _ _).2
    have H:=congrArg (fun B:InverseCLM n=>B f) hcomm
    change fockParity (2*n) (A f)=A (fockParity (2*n) f) at H
    rw [(inverseParityEigen f 0).1 hf,pow_zero,one_smul] at H
    simpa using H
  have hs:0 < σ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc:0 < τ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  have hw:0 < w:=div_pos hc hs
  have hparams:=rotation_angle_parameters θ hθ hπ.le
  change w/dilationG w=τ ∧ (dilationG w)⁻¹=σ at hparams
  have hvac:=inverseVacuum_mixed_return w hw (A f) 0 hp
  rw [hparams.1] at hvac
  have hdamp:=inverseDamp_drop_scale (A f) B (-Real.log τ) hB.le ht
  rw [hAf,one_pow] at hdamp
  have hnear:1-12*Δ ≤ ‖inverseDamp (-Real.log τ) (A f)‖^2:=by change 1-3*Δ ≤ ‖inverseDamp B (A f)‖^2 at hmax; linarith
  have hmix:=inverseOperatorGroup_mixed A hA f g 0 hf θ hθ hπ.le
  rw [hAg] at hmix
  unfold majoranaRotation at hmix
  rw [←majoranaRotationProduct_univ θ hθ hπ.le] at hmix
  dsimp only at hvac
  have H:=inverseH_physical_return w f g 0 hf
  rw [←hmix,hvac,hparams.1,hparams.2] at H
  have h1:=inverseH_norm_sq w f 0 hf
  have h2:=inverseH_norm_sq w g 0 hge
  rw [hparams.1,hparams.2,hn,one_pow] at h1
  rw [hparams.1,hparams.2,hgn,one_pow] at h2
  refine ⟨g,inverseVacuum_paired g hg hge,hge,hgn,?_⟩
  change ‖inverseH σ τ f-inverseH σ τ g‖^2 ≤ 24*Δ
  rw [norm_sub_sq (𝕜:=ℂ)]
  have Hre:=congrArg Complex.re H
  rw [Complex.ofReal_re] at Hre
  change ‖inverseH σ τ f‖^2-2*(⟪inverseH σ τ f,inverseH σ τ g⟫_ℂ).re+‖inverseH σ τ g‖^2 ≤ 24*Δ
  linarith

end YangEvenCuts
