import YangEvenCuts.StringIntervalRatio
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def stringWalkProduct (A:ℕ→E→ₗ[ℂ] E):ℕ→E→ₗ[ℂ] E
  | 0=>1
  | i+1=>A i*stringWalkProduct A i

noncomputable def stringWalkNorm (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ):ℝ:=‖stringWalkProduct A i u‖

noncomputable def stringWalkState (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ):E:=
  ((stringWalkNorm A u i:ℂ)⁻¹) • stringWalkProduct A i u

noncomputable def stringWalkLoss (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ):ℝ:=
  1-‖A i (stringWalkState A u i)‖^2

theorem stringWalk_grade (A:ℕ→E→ₗ[ℂ] E) (S:ℕ→Submodule ℂ E) (u:E) (hu:u∈S 0)
    (m:ℕ) (hA:∀ i<m,∀ x∈S i,A i x∈S (i+1)):
    ∀ i≤m,stringWalkProduct A i u∈S i:=by
  intro i
  induction i with
  | zero=>intro _; simpa [stringWalkProduct] using hu
  | succ i ih=>intro hi; rw [stringWalkProduct,mul_apply_eq_comp]; exact hA i (by omega) _ (ih (by omega))

theorem stringWalkState_grade (A:ℕ→E→ₗ[ℂ] E) (S:ℕ→Submodule ℂ E) (u:E) (hu:u∈S 0)
    (m:ℕ) (hA:∀ i<m,∀ x∈S i,A i x∈S (i+1)) (i:ℕ) (hi:i≤m):
    stringWalkState A u i∈S i:=(S i).smul_mem _ (stringWalk_grade A S u hu m hA i hi)

theorem stringWalkState_unit (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ) (hi:0<stringWalkNorm A u i):
    ‖stringWalkState A u i‖=1:=by
  unfold stringWalkState
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi]
  exact inv_mul_cancel₀ hi.ne'

theorem stringWalkState_zero (A:ℕ→E→ₗ[ℂ] E) (u:E) (hu:‖u‖=1):stringWalkState A u 0=u:=by
  simp [stringWalkState,stringWalkNorm,stringWalkProduct,hu]

theorem stringWalk_step_norm (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ) (hi:0<stringWalkNorm A u i):
    ‖A i (stringWalkState A u i)‖=stringWalkNorm A u (i+1)/stringWalkNorm A u i:=by
  unfold stringWalkState
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi]
  conv_rhs => unfold stringWalkNorm
  rw [stringWalkProduct,mul_apply_eq_comp,div_eq_mul_inv,mul_comm]
  rfl

theorem stringWalk_next (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ) (hi:0<stringWalkNorm A u i)
    (hn:0<‖A i (stringWalkState A u i)‖):
    stringWalkState A u (i+1)=((‖A i (stringWalkState A u i)‖:ℂ)⁻¹) • A i (stringWalkState A u i):=by
  rw [stringWalk_step_norm A u i hi,Complex.ofReal_div,inv_div]
  unfold stringWalkState
  rw [map_smul,smul_smul]
  have hp:(stringWalkNorm A u i:ℂ)≠0:=by exact_mod_cast hi.ne'
  have H:((stringWalkNorm A u i:ℂ)/(stringWalkNorm A u (i+1):ℂ))*(stringWalkNorm A u i:ℂ)⁻¹=
      (stringWalkNorm A u (i+1):ℂ)⁻¹:=by
    rw [div_eq_mul_inv,mul_assoc,mul_comm ((stringWalkNorm A u (i+1):ℂ)⁻¹),←mul_assoc,mul_inv_cancel₀ hp,one_mul]
  rw [H,stringWalkProduct,mul_apply_eq_comp]

theorem stringWalk_norm_pos_next (A:ℕ→E→ₗ[ℂ] E) (u:E) (i:ℕ) (hi:0<stringWalkNorm A u i)
    (hn:0<‖A i (stringWalkState A u i)‖):0<stringWalkNorm A u (i+1):=by
  rw [stringWalk_step_norm A u i hi] at hn
  exact (div_pos_iff_of_pos_right hi).mp hn

theorem stringWalk_prefix_norm_bound (A:ℕ→E→ₗ[ℂ] E) (S:ℕ→Submodule ℂ E) (u:E) (hu:u∈S 0)
    (hu1:‖u‖=1) (m:ℕ)
    (hA:∀ i<m,∀ x∈S i,A i x∈S (i+1))
    (hcontract:∀ i<m,∀ x∈S i,‖A i x‖≤‖x‖)
    (C ε:ℝ) (hC:1≤C) (hε:0≤ε) (hsmall:C^m*ε<1)
    (h0:1-‖A 0 u‖^2≤ε)
    (hcomp:∀ i<m,∀ x∈S (i+1),‖x‖=1→
        1-‖A (i+1) x‖^2≤C*(1-‖LinearMap.adjoint (A i) x‖^2)):
    ∀ i≤m,0<stringWalkNorm A u i∧stringWalkLoss A u i≤C^i*ε:=by
  intro i
  induction i with
  | zero=>
    intro hi
    refine ⟨by simp [stringWalkNorm,stringWalkProduct,hu1],?_⟩
    simpa [stringWalkLoss,stringWalkState_zero A u hu1] using h0
  | succ i ih=>
    intro hi
    obtain ⟨hpos,hloss⟩:=ih (by omega)
    have hstate1:=stringWalkState_unit A u i hpos
    have hstateG:=stringWalkState_grade A S u hu m hA i (by omega)
    have hlt:C^i*ε<1:=(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega:i≤m)) hε).trans_lt hsmall
    have hnorm:0<‖A i (stringWalkState A u i)‖:=by
      unfold stringWalkLoss at hloss
      by_contra! H
      have H0:=le_antisymm H (norm_nonneg _)
      rw [H0,zero_pow (by decide),sub_zero] at hloss
      linarith
    have hnext:=stringWalk_norm_pos_next A u i hpos hnorm
    have hnext1:=stringWalkState_unit A u (i+1) hnext
    have hnextG:=stringWalkState_grade A S u hu m hA (i+1) hi
    have hr:1-‖LinearMap.adjoint (A i) (stringWalkState A u (i+1))‖^2≤stringWalkLoss A u i:=by
      rw [stringWalk_next A u i hpos hnorm]
      exact (string_reverse_normalized (A i) (stringWalkState A u i) hstate1 hnorm).2
    have H:=hcomp i (by omega) _ hnextG hnext1
    change stringWalkLoss A u (i+1)≤_ at H
    refine ⟨hnext,H.trans ?_⟩
    have H':=mul_le_mul_of_nonneg_left (hr.trans hloss) (show 0≤C by linarith)
    exact H'.trans_eq (by rw [pow_succ]; ring)

theorem stringWalk_prod (A:ℕ→E→ₗ[ℂ] E) (u:E) (hu1:‖u‖=1) (m:ℕ)
    (hpos:∀ i≤m,0<stringWalkNorm A u i):
    ∏ i∈Finset.range m,‖A i (stringWalkState A u i)‖^2=(stringWalkNorm A u m)^2:=by
  induction m with
  | zero=>simp [stringWalkNorm,stringWalkProduct,hu1]
  | succ m ih=>
    have hp:=hpos m (by omega)
    rw [Finset.prod_range_succ,ih (fun i hi=>hpos i (by omega)),stringWalk_step_norm A u m hp]
    field_simp [hp.ne']
    <;> ring

theorem stringWalk_norm_loss (A:ℕ→E→ₗ[ℂ] E) (S:ℕ→Submodule ℂ E) (u:E) (hu:u∈S 0)
    (hu1:‖u‖=1) (m:ℕ)
    (hA:∀ i<m,∀ x∈S i,A i x∈S (i+1))
    (hcontract:∀ i<m,∀ x∈S i,‖A i x‖≤‖x‖)
    (C ε:ℝ) (hC:1≤C) (hε:0≤ε) (hsmall:C^m*ε<1)
    (h0:1-‖A 0 u‖^2≤ε)
    (hcomp:∀ i<m,∀ x∈S (i+1),‖x‖=1→
        1-‖A (i+1) x‖^2≤C*(1-‖LinearMap.adjoint (A i) x‖^2)):
    0<stringWalkNorm A u m∧1-(stringWalkNorm A u m)^2≤(m:ℝ)*C^m*ε:=by
  have H:=stringWalk_prefix_norm_bound A S u hu hu1 m hA hcontract C ε hC hε hsmall h0 hcomp
  refine ⟨(H m le_rfl).1,?_⟩
  rw [←stringWalk_prod A u hu1 m (fun i hi=>(H i hi).1)]
  refine (string_loss_prod m (fun i=>‖A i (stringWalkState A u i)‖^2) ?_).trans ?_
  · intro i hi
    have Hc:=hcontract i hi _ (stringWalkState_grade A S u hu m hA i hi.le)
    rw [stringWalkState_unit A u i (H i hi.le).1] at Hc
    exact ⟨sq_nonneg _,by nlinarith [norm_nonneg (A i (stringWalkState A u i))]⟩
  · calc
      _≤∑ i∈Finset.range m,C^m*ε:=by
        apply Finset.sum_le_sum
        intro i hi
        exact (H i (Finset.mem_range.mp hi).le).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Finset.mem_range.mp hi).le) hε)
      _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end
end YangEvenCuts
