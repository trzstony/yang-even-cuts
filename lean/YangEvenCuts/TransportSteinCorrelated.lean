import YangEvenCuts.TransportSteinProduct
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 500000
noncomputable def transportTriangular (a b c:ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ):=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ+c • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem transportTriangular_apply (a b c:ℝ) (p:ℝ×ℝ):
    transportTriangular a b c p=(a*p.1,b*p.1+c*p.2):=by
  simp [transportTriangular,smul_eq_mul]

theorem transportTriangular_left_inv (a b c:ℝ) (ha:a≠0) (hc:c≠0) (p:ℝ×ℝ):
    transportTriangular a⁻¹ (-b/(a*c)) c⁻¹ (transportTriangular a b c p)=p:=by
  rw [transportTriangular_apply,transportTriangular_apply]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem transportTriangular_right_inv (a b c:ℝ) (ha:a≠0) (hc:c≠0) (p:ℝ×ℝ):
    transportTriangular a b c (transportTriangular a⁻¹ (-b/(a*c)) c⁻¹ p)=p:=by
  rw [transportTriangular_apply,transportTriangular_apply]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem transportTriangular_ae_diff (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (a b c:ℝ) (ha:a≠0) (hc:c≠0):
    ∀ᵐ p ∂transportNormalProd,DifferentiableAt ℝ F (transportTriangular a b c p):=by
  let T:=transportTriangular a b c
  let U:=transportTriangular a⁻¹ (-b/(a*c)) c⁻¹
  let G:=F ∘ T
  have hG:LipschitzWith _ G:=hF.comp T.lipschitzWith
  filter_upwards [transportNormalProd_ae_diff G _ hG] with p hp
  have he:F=G ∘ U:=by funext q; exact (congrArg F (transportTriangular_right_inv a b c ha hc q)).symm
  have hU:U (T p)=p:=transportTriangular_left_inv a b c ha hc p
  have hh:DifferentiableAt ℝ G (U (T p)):=by rw [hU]; exact hp
  rw [he]
  exact hh.comp (T p) U.differentiableAt

theorem transportTriangular_fderiv (F:ℝ×ℝ→ℂ) (a b c:ℝ) (p v:ℝ×ℝ)
    (h:DifferentiableAt ℝ F (transportTriangular a b c p)):
    fderiv ℝ (F ∘ transportTriangular a b c) p v=
      fderiv ℝ F (transportTriangular a b c p) (transportTriangular a b c v):=by
  rw [(h.hasFDerivAt.comp p (transportTriangular a b c).hasFDerivAt).fderiv]
  rfl

theorem transport_fderiv_decomp (F:ℝ×ℝ→ℂ) (p:ℝ×ℝ) (a b:ℝ):
    fderiv ℝ F p (a,b)=a • fderiv ℝ F p (1,0)+b • fderiv ℝ F p (0,1):=by
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  ext <;> simp

theorem transportTriangular_derivative_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (a b c:ℝ) (v:ℝ×ℝ):
    Integrable (fun p=>fderiv ℝ F (transportTriangular a b c p) v) transportNormalProd:=by
  apply Integrable.of_bound ((measurable_fderiv_apply_const ℝ F v).comp
    (transportTriangular a b c).continuous.measurable).aestronglyMeasurable ((K:ℝ)*‖v‖)
  filter_upwards with p
  exact ((fderiv ℝ F _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _))

theorem transport_stein_triangular_aux (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hbF:∀ p,‖F p‖≤A) (a b c:ℝ) (ha:a≠0) (hc:c≠0):
    let T:=transportTriangular a b c
    let D₁:=∫ p,fderiv ℝ F (T p) (1,0) ∂transportNormalProd
    let D₂:=∫ p,fderiv ℝ F (T p) (0,1) ∂transportNormalProd
    (∫ p,p.1 • F (T p) ∂transportNormalProd)=a • D₁+b • D₂ ∧
    (∫ p,p.2 • F (T p) ∂transportNormalProd)=c • D₂:=by
  dsimp only
  let T:=transportTriangular a b c
  let G:=F ∘ T
  have hG:LipschitzWith _ G:=hF.comp T.lipschitzWith
  have haed:=transportTriangular_ae_diff F K hF a b c ha hc
  have hI₁:=transportTriangular_derivative_integrable F K hF a b c (1,0)
  have hI₂:=transportTriangular_derivative_integrable F K hF a b c (0,1)
  constructor
  · have h:=transport_stein_product_first G _ hG A hA (fun p=>hbF (T p))
    change (∫ p,p.1 • F (T p) ∂transportNormalProd)=_ at h
    rw [h]
    have he:(fun p=>fderiv ℝ G p (1,0))=ᵐ[transportNormalProd]
        (fun p=>a • fderiv ℝ F (T p) (1,0)+b • fderiv ℝ F (T p) (0,1)):=by
      filter_upwards [haed] with p hp
      rw [show fderiv ℝ G p (1,0)=fderiv ℝ F (T p) (T (1,0)) from transportTriangular_fderiv F a b c p (1,0) hp]
      simp only [T,transportTriangular_apply,mul_one,mul_zero,add_zero]
      exact transport_fderiv_decomp F _ a b
    rw [integral_congr_ae he]
    change (∫ p, ((a • (fun q=>fderiv ℝ F (T q) (1,0))) p)+((b • (fun q=>fderiv ℝ F (T q) (0,1))) p) ∂transportNormalProd)=_
    rw [integral_add (hI₁.smul a) (hI₂.smul b)]
    simp only [Pi.smul_apply,integral_smul]
  · have h:=transport_stein_product_second G _ hG A hA (fun p=>hbF (T p))
    change (∫ p,p.2 • F (T p) ∂transportNormalProd)=_ at h
    rw [h]
    have he:(fun p=>fderiv ℝ G p (0,1))=ᵐ[transportNormalProd]
        (fun p=>c • fderiv ℝ F (T p) (0,1)):=by
      filter_upwards [haed] with p hp
      rw [show fderiv ℝ G p (0,1)=fderiv ℝ F (T p) (T (0,1)) from transportTriangular_fderiv F a b c p (0,1) hp]
      simp only [T,transportTriangular_apply,mul_zero,mul_one,zero_add]
      rw [transport_fderiv_decomp,zero_smul,zero_add]
    rw [integral_congr_ae he,integral_smul]
theorem transport_stein_triangular (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hbF:∀ p,‖F p‖≤A) (a b c:ℝ) (ha:a≠0) (hc:c≠0):
    let T:=transportTriangular a b c
    let D₁:=∫ p,fderiv ℝ F (T p) (1,0) ∂transportNormalProd
    let D₂:=∫ p,fderiv ℝ F (T p) (0,1) ∂transportNormalProd
    (∫ p,(T p).1 • F (T p) ∂transportNormalProd)=a^2 • D₁+(a*b) • D₂ ∧
    (∫ p,(T p).2 • F (T p) ∂transportNormalProd)=(a*b) • D₁+(b^2+c^2) • D₂:=by
  dsimp only
  let T:=transportTriangular a b c
  obtain ⟨h₁,h₂⟩:=transport_stein_triangular_aux F K hF A hA hbF a b c ha hc
  have hX:Integrable (fun p:ℝ×ℝ=>p.1 • F (T p)) transportNormalProd:=by
    apply ((transport_standard_gaussian_id_integrable.comp_fst (gaussianReal 0 1)).norm.const_mul A).mono'
    · exact (continuous_fst.smul (hF.continuous.comp T.continuous)).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_smul,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hbF _) (norm_nonneg _)
  have hY:Integrable (fun p:ℝ×ℝ=>p.2 • F (T p)) transportNormalProd:=by
    apply ((transport_standard_gaussian_id_integrable.comp_snd (gaussianReal 0 1)).norm.const_mul A).mono'
    · exact (continuous_snd.smul (hF.continuous.comp T.continuous)).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_smul,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hbF _) (norm_nonneg _)
  constructor
  · simp only [transportTriangular_apply, mul_smul,integral_smul]
    simp only [transportTriangular_apply] at h₁
    rw [h₁]
    simp only [smul_add,smul_smul,pow_two]
  · simp only [transportTriangular_apply,add_smul,mul_smul]
    change (∫ p, (b • (fun q:ℝ×ℝ=>q.1 • F (T q))) p+(c • (fun q:ℝ×ℝ=>q.2 • F (T q))) p ∂transportNormalProd)=_
    rw [integral_add (hX.smul b) (hY.smul c)]
    simp only [Pi.smul_apply,integral_smul]
    rw [h₁,h₂]
    simp only [smul_add,smul_smul,pow_two,add_smul]
    rw [mul_comm b a,add_assoc]
    simp only [transportTriangular_apply]
end YangEvenCuts
