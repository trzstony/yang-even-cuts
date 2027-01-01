import YangEvenCuts.V3PositiveFamilyScale
import YangEvenCuts.WickContractFamily

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n p q j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1000000
theorem v3Physical_contract_family (b B α S μ:ℝ) (w₀:Form (2*n) 2)
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hkJ:k≤2*wickJ p) (he:Even k)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) a*‖gradeEmbed w‖)
    (hcur:∀ w:Form (2*n+2*n) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) k*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) (2+k)) (hv:‖gradeEmbed v‖=1)
    (z₁ z₂:HilbertForm (2*n+2*n) 2) (hz1:‖z₁‖=1) (hz2:‖z₂‖=1) (hz12:Inner.inner ℂ z₁ z₂=0)
    (M:ℝ) (hM:0≤M)
    (hD:∀ x:HilbertForm (2*n+2*n) 2,Inner.inner ℂ z₁ x=0→Inner.inner ℂ z₂ x=0→
      ‖wickContractMap v x‖≤M*‖x‖) :
    (∑ I:DetIndex (2*n+2*n) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2)≤
      (wickT B (wickJ p) k)^2*
      (‖wickContractMap v z₁‖^2+‖wickContractMap v z₂‖^2+
       8*Real.exp 1*(M^2+((2+k).choose 2:ℝ)/(wickM p:ℝ))) := by
  let E:=HilbertForm (2*n+2*n) 2
  let F:=HilbertForm (2*n+2*n) k
  let D:=wickContractMap v
  let W:=wickGradeMap (a:=k) b ξ
  let e:=EuclideanSpace.basisFun (DetIndex (2*n+2*n) 2) ℂ
  let P:=wickPerpProj z₁ z₂
  let D₀:=D.comp P
  have hD₀ (x:E):‖D₀ x‖≤M*‖x‖:=by
    obtain ⟨h1,h2⟩:=wickPerpProj_orth z₁ z₂ x hz1 hz2 hz12
    exact (hD (P x) h1 h2).trans (mul_le_mul_of_nonneg_left (wickPerpProj_contract z₁ z₂ x hz1 hz2 hz12) hM)
  have htr:∑ i,‖D₀ (e i)‖^2≤((2+k).choose 2:ℝ):=by
    have hsplit:=wickHS_perp_split e D z₁ z₂ hz1 hz2 hz12
    have ht:=wickContractMap_trace v
    rw [hv,one_pow,mul_one] at ht
    change (∑ i,‖D (e i)‖^2)=_ at ht
    rw [ht] at hsplit
    change (↑((2+k).choose 2):ℝ)=‖D z₁‖^2+‖D z₂‖^2+∑ i,‖D₀ (e i)‖^2 at hsplit
    linarith [sq_nonneg ‖D z₁‖,sq_nonneg ‖D z₂‖]
  let h:=wickGram_left_symmetric D₀
  let V:=h.eigenvectorBasis rfl
  let lam:=h.eigenvalues rfl
  have hlt:∀ i,0≤lam i:=fun i=>wickGram_left_eig_nonneg D₀
  have hlam:∀ i,lam i≤M^2:=fun i=>wickGram_left_eig_bound D₀ M hM hD₀ i
  have htr':(∑ i,lam i)≤((2+k).choose 2:ℝ):=(wickGram_left_trace D₀ e).le.trans htr
  have hV:Orthonormal ℂ (fun i=>gradeEmbed (WithLp.ofLp (V i))) := by
    rw [orthonormal_iff_ite]
    intro i l
    rw [gradeEmbed_hilbert_inner]
    exact (orthonormal_iff_ite.mp V.orthonormal) i l
  have hfamily:=v3Physical_positive_family_scaled b B α S μ w₀ hp hpq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq (le_refl k) hkJ he ξ hξ
    (fun i=>WithLp.ofLp (V i)) hV hprev lam (M^2) (sq_nonneg _) hlt hlam
  have hf: (∑ i,‖W (D₀ (e i))‖^2)≤8*Real.exp 1*(M^2+((2+k).choose 2:ℝ)/(wickM p:ℝ))*(wickT B (wickJ p) k)^2:=by
    rw [wickGram_left_output D₀ W e]
    apply hfamily.trans
    have hm:0≤(wickM p:ℝ):=by positivity
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_right (div_le_div_of_nonneg_right htr' hm) _
  have hW (x:F):‖W x‖≤wickT B (wickJ p) k*‖x‖:=by
    have hh:=hcur (WithLp.ofLp x)
    rw [wickGrade_hilbert_norm] at hh
    exact hh
  have hsum: (∑ I:DetIndex (2*n+2*n) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2)=∑ i,‖W (D (e i))‖^2:=by
    apply Finset.sum_congr rfl
    intro i _
    change _=‖wickFock b (gradeEmbed (WithLp.ofLp (D (e i)))) ξ‖^2
    rw [wickContractMap_basis]
  rw [hsum]
  have hs:=wickHS_perp_split e (W.comp D) z₁ z₂ hz1 hz2 hz12
  change (∑ i,‖W (D (e i))‖^2)=‖W (D z₁)‖^2+‖W (D z₂)‖^2+∑ i,‖W (D₀ (e i))‖^2 at hs
  rw [hs]
  have hT:0≤wickT B (wickJ p) k:=by
    have hB0:0<B:=by
      have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
      linarith
    exact (wickT_pos hB0 (wickStableNumeric hp hlarge).1 k).le
  have h₁:=pow_le_pow_left₀ (norm_nonneg _) (hW (D z₁)) 2
  have h₂:=pow_le_pow_left₀ (norm_nonneg _) (hW (D z₂)) 2
  rw [mul_pow] at h₁ h₂
  nlinarith only [h₁,h₂,hf]


end
end YangEvenCuts
