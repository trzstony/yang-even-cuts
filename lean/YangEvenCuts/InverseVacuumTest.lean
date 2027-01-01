import YangEvenCuts.InverseGroupMixedReturn
import YangEvenCuts.InverseH
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseMinor_vacuum (K I:Finset (Fin d)):
    inverseMinor (fockDelta ∅) K I=if K=∅ ∧ I=∅ then 1 else 0:=by
  unfold inverseMinor
  by_cases hK:K=∅ <;> by_cases hI:I=∅
  · subst K I; simp [fockDelta_apply,shuffleSign]
  · subst K; simp [fockDelta_apply,hI]
  · subst I; simp [fockDelta_apply,hK]
  · have he:K∪I≠∅:=by simp [hK]
    simp [fockDelta_apply,hK,hI,he]

theorem inverseH_vacuum (σ τ:ℝ) (I J:Finset (Fin d)):
    inverseH σ τ (fockDelta ∅) (I,J)=if I=∅ ∧ J=∅ then 1 else 0:=by
  rw [inverseH_coeff]
  simp_rw [inverseMinor_vacuum]
  by_cases hI:I=∅ <;> by_cases hJ:J=∅
  · subst I J
    simp only [true_and,Finset.card_empty,zero_add,pow_zero,one_mul,if_true]
    rw [Finset.sum_eq_single (∅:Finset (Fin d))]
    · simp
    · intro K hK hne; simp [hne]
    · simp
  · simp [hJ]
  · simp [hI]
  · simp [hI]

theorem inverseH_vacuum_inner (σ τ:ℝ) (f:Reused.Fk (Fin d)):
    ⟪inverseH σ τ f,inverseH σ τ (fockDelta ∅)⟫_ℂ=
      ∑ K:Finset (Fin d),(τ:ℂ)^K.card*(‖f K‖^2:ℝ):=by
  rw [PiLp.inner_apply,Finset.sum_eq_single (∅,∅)]
  · rw [RCLike.inner_apply,inverseH_vacuum,if_pos ⟨rfl,rfl⟩,one_mul,inverseH_coeff]
    simp only [Finset.card_empty,zero_add,pow_zero,one_mul,map_sum,map_mul,map_pow,starRingEnd_apply,star_star]
    apply Finset.sum_congr rfl
    intro K hK
    have H:inverseMinor f K ∅=f K:=by simp [inverseMinor,shuffleSign]
    rw [H,show star (τ:ℂ)=(τ:ℂ) from Complex.conj_ofReal _]
    rw [mul_assoc,Complex.star_def,Complex.mul_conj']
    push_cast
    rfl
  · intro q hq hne
    obtain ⟨I,J⟩:=q
    rw [RCLike.inner_apply,inverseH_vacuum,if_neg]
    · simp
    · intro H; exact hne (Prod.ext H.1 H.2)
  · simp

theorem inverseVacuum_mixed_return (w:ℝ) (hw:0 < w) (f:Reused.Fk (Fin d)) (p:ℕ) (hf:InverseFixedParity p f):
    let τ:=w/dilationG w
    ⟪blockTensor f (fockDelta ∅),physicalRotationWeighted (fun _=>w) Finset.univ (blockTensor f (fockDelta ∅))⟫_ℂ=
      (‖inverseDamp (-Real.log τ) f‖^2:ℝ):=by
  dsimp only
  rw [←inverseH_physical_return _ _ _ p hf,inverseH_vacuum_inner,inverseDamp_norm_sq,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro K hK
  have hτ:0 < w/dilationG w:=div_pos hw (dilationG_pos _)
  rw [neg_neg,mul_comm (Real.log _) (K.card:ℝ),Real.exp_nat_mul,Real.exp_log hτ]
  push_cast
  ring

end YangEvenCuts
