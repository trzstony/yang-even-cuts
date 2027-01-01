import YangEvenCuts.InverseReturnBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 450000
variable {d:ℕ}

noncomputable def inverseM (j:ℕ) (f:Reused.Fk (Fin d)):CopyFock (Fin d):=
  WithLp.toLp 2 (fun p=>if p.1.card+p.2.card=2*j then inverseH 1 1 f p else 0)

theorem inverseMinor_weight_const (γ:ℝ) (f:Reused.Fk (Fin d)) (K I:Finset (Fin d)):
    inverseMinor (fockD (fun _=>γ) f) K I=(γ:ℂ)^(K.card+I.card)*inverseMinor f K I:=by
  unfold inverseMinor
  split_ifs with h
  · rw [fockD_apply,fockWeight_const,Finset.card_union_of_disjoint h]
    ring
  · ring

theorem inverseH_odd_zero (σ τ:ℝ) (f:Reused.Fk (Fin d)) (e:ℕ)
    (hf:InverseFixedParity e f) (I J:Finset (Fin d)) (hodd:¬Even (I.card+J.card)):
    inverseH σ τ f (I,J)=0:=by
  rw [inverseH_coeff]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro K hK
  unfold inverseMinor
  by_cases hi:Disjoint K I <;> by_cases hj:Disjoint K J
  · rw [if_pos hi,if_pos hj]
    have hc₁:=Finset.card_union_of_disjoint hi
    have hc₂:=Finset.card_union_of_disjoint hj
    by_cases hp:(K∪I).card%2=e%2
    · have hz:f (K∪J)=0:=hf _ (by rw [Nat.even_iff] at hodd; omega)
      simp [hz]
    · simp [hf _ hp]
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]

theorem inverseH_M_coeff (σ γ:ℝ) (hσ:0≤σ) (hγ:0<γ) (f:Reused.Fk (Fin d))
    (I J:Finset (Fin d)) (j:ℕ) (hij:I.card+J.card=2*j):
    inverseH σ γ f (I,J)=((σ/γ:ℝ):ℂ)^j*inverseM j (fockD (fun _=>Real.sqrt γ) f) (I,J):=by
  rw [inverseH_coeff]
  unfold inverseM
  change _=((σ/γ:ℝ):ℂ)^j*(if I.card+J.card=2*j then inverseH 1 1 (fockD (fun _=>Real.sqrt γ) f) (I,J) else 0)
  rw [if_pos hij,inverseH_coeff]
  simp only [Real.sqrt_one,Complex.ofReal_one,one_pow,one_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  rw [inverseMinor_weight_const,inverseMinor_weight_const,star_mul,star_pow,show star (Real.sqrt γ:ℂ)=(Real.sqrt γ:ℂ) by simp]
  have hγsq:((Real.sqrt γ:ℝ):ℂ)^2=(γ:ℂ):=by exact_mod_cast Real.sq_sqrt hγ.le
  have hσsq:((Real.sqrt σ:ℝ):ℂ)^2=(σ:ℂ):=by exact_mod_cast Real.sq_sqrt hσ
  rw [hij,pow_mul,hσsq]
  have hp:(Real.sqrt γ:ℂ)^(K.card+I.card)*(Real.sqrt γ:ℂ)^(K.card+J.card)=
    (γ:ℂ)^(K.card+j):=by rw [←pow_add,show K.card+I.card+(K.card+J.card)=2*(K.card+j) by omega,pow_mul,hγsq]
  calc
    _=(σ:ℂ)^j*(γ:ℂ)^K.card*star (inverseMinor f K I)*inverseMinor f K J:=by ring
    _=((σ/γ:ℝ):ℂ)^j*((Real.sqrt γ:ℂ)^(K.card+I.card)*(Real.sqrt γ:ℂ)^(K.card+J.card))*star (inverseMinor f K I)*inverseMinor f K J:=by
      rw [hp,Complex.ofReal_div,div_pow,pow_add]
      field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']
    _=_:=by ring


theorem inverseM_apply (j:ℕ) (f:Reused.Fk (Fin d)) (I J:Finset (Fin d)):
    inverseM j f (I,J)=if I.card+J.card=2*j then inverseH 1 1 f (I,J) else 0:=rfl

theorem inverseH_M_norm_expansion (σ γ:ℝ) (hσ:0≤σ) (hγ:0<γ) (f:Reused.Fk (Fin d)) (e:ℕ)
    (hf:InverseFixedParity e f):
    ‖inverseH σ γ f‖^2=
      ∑ j∈Finset.range (d+1),((σ/γ)^2)^j*‖inverseM j (fockD (fun _=>Real.sqrt γ) f)‖^2:=by
  let g:=fockD (fun _=>Real.sqrt γ) f
  have he (q:Finset (Fin d)×Finset (Fin d)):
      ‖inverseH σ γ f q‖^2=∑ j∈Finset.range (d+1),((σ/γ)^2)^j*‖inverseM j g q‖^2:=by
    obtain ⟨I,J⟩:=q
    by_cases h:Even (I.card+J.card)
    · obtain ⟨j,hj⟩:=h
      have hj':I.card+J.card=2*j:=by omega
      have hI:I.card≤d:=by simpa only [Fintype.card_fin] using Finset.card_le_univ I
      have hJ:J.card≤d:=by simpa only [Fintype.card_fin] using Finset.card_le_univ J
      have hjd:j≤d:=by omega
      rw [Finset.sum_eq_single j]
      · rw [inverseH_M_coeff σ γ hσ hγ f I J j hj',norm_mul,norm_pow,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j 2]
      · intro k hk hne
        rw [inverseM_apply,if_neg (by omega),norm_zero,zero_pow (by decide),mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [inverseH_odd_zero σ γ f e hf I J h,norm_zero,zero_pow (by decide)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [inverseM_apply,if_neg (fun hj=>h ⟨j,by omega⟩),norm_zero,zero_pow (by decide),mul_zero]
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [he,EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]

theorem inverseM_zero_coeff (f:Reused.Fk (Fin d)):
    inverseM 0 f (∅,∅)=((‖f‖^2:ℝ):ℂ):=by
  rw [inverseM_apply,if_pos (by simp),inverseH_coeff,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
  simp only [Finset.card_empty,zero_add,pow_zero,one_mul,Complex.ofReal_one,one_pow]
  apply Finset.sum_congr rfl
  intro K hK
  have hsign:shuffleSign K (∅:Finset (Fin d))=1:=by simp [shuffleSign]
  simp only [inverseMinor,Finset.disjoint_empty_right,if_true,Finset.union_empty,hsign,one_mul]
  rw [Complex.ofReal_pow,←Complex.conj_mul',←Complex.star_def]

theorem inverseM_zero_norm (f:Reused.Fk (Fin d)):‖inverseM 0 f‖^2=‖f‖^4:=by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single ((∅,∅):Finset (Fin d)×Finset (Fin d))]
  · rw [inverseM_zero_coeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←pow_mul]
  · intro q hq hne
    obtain ⟨I,J⟩:=q
    rw [inverseM_apply,if_neg, norm_zero,zero_pow (by decide)]
    intro h
    have hI:I.card=0:=by omega
    have hJ:J.card=0:=by omega
    exact hne (by simp [Finset.card_eq_zero.mp hI,Finset.card_eq_zero.mp hJ])
  · simp

theorem inverse_return_M_expansion (w:ℝ) (hw:0<w) (f:Reused.Fk (Fin d)) (e:ℕ) (hf:InverseFixedParity e f):
    let σ:ℝ:=(dilationG w)⁻¹
    let γ:ℝ:=w/dilationG w
    let h:ℝ:=(σ/γ)^2
    (⟪blockTensor f f,physicalRotationWeighted (fun _=>w) Finset.univ (blockTensor f f)⟫_ℂ).re=
      ∑ j∈Finset.range (d+1),h^j*‖inverseM j (fockD (fun _=>Real.sqrt γ) f)‖^2:=by
  dsimp only
  rw [inverseH_real_return w f e hf,Complex.ofReal_re]
  exact inverseH_M_norm_expansion _ _ (by positivity [dilationG_pos w]) (div_pos hw (dilationG_pos w)) f e hf
end YangEvenCuts
