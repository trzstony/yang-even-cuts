import YangEvenCuts.InverseGraphProduct
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem norm_fockDelta {d:ℕ} (S:Finset (Fin d)):‖fockDelta S‖=1:=by
  have H:‖fockDelta S‖^2=1:=by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),fockDelta_inner_left,fockDelta_apply,if_pos rfl]; norm_num
  nlinarith [norm_nonneg (fockDelta S),H]

noncomputable def inverseRegularParameter (b:Fin n→ℝ) (i:Fin n):ℝ:=(b i)^2/(1+(b i)^2)
noncomputable def inverseRegularConstant (b:Fin n→ℝ):ℝ:=∏ i:Fin n,(Real.sqrt (1+(b i)^2))⁻¹

theorem inverseRegularParameter_bounds (b:Fin n→ℝ) (i:Fin n):
    0 ≤ inverseRegularParameter b i ∧ inverseRegularParameter b i ≤ 1:=by
  unfold inverseRegularParameter
  constructor
  · positivity
  · exact (div_le_one (by positivity)).2 (by linarith)

theorem inverseRegularConstant_pos (b:Fin n→ℝ):0 < inverseRegularConstant b:=by
  unfold inverseRegularConstant
  exact Finset.prod_pos (fun i _=>inv_pos.mpr (Real.sqrt_pos.2 (by positivity)))

theorem inverseRegularParameter_sqrt (b:Fin n→ℝ) (hb:∀ i,0 ≤ b i) (i:Fin n):
    Real.sqrt (inverseRegularParameter b i)=b i*(Real.sqrt (1+(b i)^2))⁻¹ ∧
    Real.sqrt (1-inverseRegularParameter b i)=(Real.sqrt (1+(b i)^2))⁻¹:=by
  unfold inverseRegularParameter
  constructor
  · rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (hb i),div_eq_mul_inv]
  · rw [show 1-(b i)^2/(1+(b i)^2)=1/(1+(b i)^2) by field_simp; ring]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,one_div]

theorem inverseRegularCoeff_normalize (b:Fin n→ℝ) (hb:∀ i,0 ≤ b i) (I:Finset (Fin n)):
    inversePairedCoeff (inverseRegularParameter b) I=inverseRegularConstant b*(∏ i∈I,b i):=by
  unfold inversePairedCoeff inverseRegularConstant
  simp_rw [(inverseRegularParameter_sqrt b hb _).1,(inverseRegularParameter_sqrt b hb _).2]
  rw [Finset.prod_mul_distrib]
  rw [mul_assoc,Finset.prod_mul_prod_compl]
  ring

theorem inverseRegularProduct_normalize (b:Fin n→ℝ) (hb:∀ i,0 ≤ b i):
    inversePairedProduct (inverseRegularParameter b)=(inverseRegularConstant b:ℂ) • inverseRegularProduct b:=by
  unfold inversePairedProduct inverseRegularProduct
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [inverseRegularCoeff_normalize b hb I,smul_smul,Complex.ofReal_mul,Complex.ofReal_prod]

theorem inverseRegularProduct_norm (b:Fin n→ℝ) (hb:∀ i,0 ≤ b i):
    inverseRegularConstant b*‖inverseRegularProduct b‖=1:=by
  have H:=inversePairedProduct_norm (inverseRegularParameter b) (inverseRegularParameter_bounds b)
  rw [inverseRegularProduct_normalize b hb,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inverseRegularConstant_pos b)] at H
  exact H

theorem inverseRegular_normalized_state (b:Fin n→ℝ) (hb:∀ i,0 ≤ b i) (f:PlaneFock n) (hn:‖f‖=1)
    (hreg:f=f ∅ • inverseRegularProduct b):
    ∃ ζ:ℂ,‖ζ‖=1∧f=ζ • inversePairedProduct (inverseRegularParameter b):=by
  let c:=inverseRegularConstant b
  have hc:0<c:=inverseRegularConstant_pos b
  have H:=congrArg norm hreg
  rw [hn,norm_smul] at H
  have H':c*‖inverseRegularProduct b‖=1:=inverseRegularProduct_norm b hb
  have hn0:‖inverseRegularProduct b‖≠0:=by intro h; rw [h,mul_zero] at H'; norm_num at H'
  have hf0:‖f ∅‖=c:=mul_right_cancel₀ hn0 (H.symm.trans H'.symm)
  let ζ:=f ∅/(c:ℂ)
  refine ⟨ζ,?_,?_⟩
  · rw [norm_div,hf0,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,div_self hc.ne']
  · rw [inverseRegularProduct_normalize b hb,smul_smul]
    have he:ζ*(c:ℂ)=f ∅:=div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')
    rw [he]
    exact hreg

theorem inverseVacuum_regular_paired (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (h0:A (fockDelta ∅) ∅≠0):
    ∃ (e:Frame (2*n)) (p:Fin n→ℝ) (ζ:ℂ),(∀ i,0 ≤ p i∧p i ≤ 1)∧‖ζ‖=1∧A (fockDelta ∅)=inversePairedInFrame e p ζ:=by
  obtain ⟨e,b,B,hB,hb,he,hvac,hform⟩:=inverseVacuum_regular_frame A hA h0
  let g:=B (fockDelta ∅)
  have hg0:g ∅≠0:=by change B (fockDelta ∅) ∅≠0; rwa [hvac]
  obtain ⟨K,hK⟩:=inverseVacuum_graph B hB hg0
  have hKform:∀ i j,K i j= -skewOfForm (inversePairForm b) i j:=by
    intro i j
    rw [←hform]
    exact inverseGraphForm_skew K g hg0 hK i j
  have hreg:=inverseRegular_graph_product b K g hK hKform
  have hgn:‖g‖=1:=by
    change ‖B (fockDelta ∅)‖=1
    rw [inverseOperatorGroup_norm B hB]
    exact norm_fockDelta _
  obtain ⟨ζ,hζ,hg⟩:=inverseRegular_normalized_state b hb g hgn hreg
  refine ⟨e,inverseRegularParameter b,ζ,inverseRegularParameter_bounds b,hζ,?_⟩
  rw [he]
  change frameExteriorMap e g=_
  rw [hg,map_smul]
  rfl

end YangEvenCuts
