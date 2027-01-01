import YangEvenCuts.TransportWeightedExpansion
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {n:ℕ}

noncomputable def transportSlotScalar (n b h:ℕ):ℝ:=
  transportBinomWeight n h ((b:ℝ)/n)*(fractionV ((b:ℝ)/n))^(2*h)/(Real.sqrt (1-(b:ℝ)/n))^n

theorem transport_weighted_component_value (w:Form (2*n) 2) (b h:ℕ) (K u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x) (hh:h∈transportYSupport n b K):
    transportWeightedComponent w b h K u x=
      (transportSlotScalar n b h:ℂ) •
        transportShift (transportP w (particleR n b)) ((h:ℤ)-b) (transportPhase (twoFormLower w) (particleR n b) u x):=by
  classical
  unfold transportWeightedComponent
  rw [if_pos hh,transportWeightedSlot_grade b _ (transportYComponent_grade w b h u x hx)]
  unfold transportYComponent transportSlotScalar
  rw [smul_smul]
  push_cast
  congr 1
  ring

theorem transport_support_allowed (r s t:ℕ) (K:ℝ) (p:ℕ×ℕ) (hp:p∈transportMultiTriangle (r+s+t)):
    let n:=r+s+t
    let j:=n-p.1-p.2
    (p.1∈transportYSupport n r K ∧ p.2∈transportYSupport n s K ∧ j∈transportYSupport n t K)↔
      transportAllowed n r s t K 3 (transportCenterEmbedding r s p):=by
  classical
  dsimp only
  let n:=r+s+t
  let j:=n-p.1-p.2
  have hsum:p.1+p.2≤n:=(transportMultiTriangle_mem _ _).1 hp
  have hj:(j:ℤ)=(n:ℤ)-p.1-p.2:=by omega
  have hjR:(j:ℝ)=(n:ℝ)-p.1-p.2:=by exact_mod_cast hj
  have hthird:(j:ℝ)-(t:ℝ)= -(((p.1:ℝ)-r)+((p.2:ℝ)-s)):=by dsimp only [n] at hjR; push_cast at hjR; linarith
  have he₁:p.1<n+1:=by omega
  have he₂:p.2<n+1:=by omega
  have he₃:j<n+1:=by omega
  dsimp only [n,j] at he₁ he₂ he₃
  unfold transportAllowed transportYSupport
  simp only [Finset.mem_filter,Finset.mem_range,he₁,he₂,he₃,true_and]
  change (|(p.1:ℝ)-r|≤_ ∧ |(p.2:ℝ)-s|≤_ ∧ |(j:ℝ)-t|≤_) ↔
    (|(((p.1:ℤ)-r:ℤ):ℝ)|≤_ ∧ |(((p.2:ℤ)-s:ℤ):ℝ)|≤_ ∧
      |(((p.1:ℤ)-r:ℤ):ℝ)+(((p.2:ℤ)-s:ℤ):ℝ)|≤_)
  push_cast
  rw [hthird,abs_neg]

attribute [local irreducible] transportP transportShift twoFormLower fullVolume transportSymbol gradeProject transportWeightedComponent transportSlotScalar transportMultinomialMass transportYSupport in
set_option maxHeartbeats 1200000 in
theorem transport_weighted_term (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K u v:ℝ)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z)
    (p:ℕ×ℕ) (hp:p∈transportMultiTriangle (r+s+t)):
    let n:=r+s+t
    let j:=n-p.1-p.2
    fullVolume (transportWeightedComponent w r p.1 K u x) (transportWeightedComponent w s p.2 K v y)
      (transportWeightedComponent w t j K (-u-v) z)=
    (transportMultiCenteredMass r s t (transportCenterEmbedding r s p):ℂ)*
      transportTruncatedGrid w x y z r s t K (transportCharacter (u,v)) (transportCenterEmbedding r s p):=by
  classical
  dsimp only
  let n:=r+s+t
  let j:=n-p.1-p.2
  have hsum:p.1+p.2≤n:=(transportMultiTriangle_mem _ _).1 hp
  have hj:(j:ℤ)-t= -( (p.1:ℤ)-r)-((p.2:ℤ)-s):=by omega
  have he:=transport_support_allowed r s t K p hp
  dsimp only at he
  unfold transportTruncatedGrid
  split_ifs with hgood
  · obtain ⟨h₁,h₂,h₃⟩:=he.mpr hgood
    rw [transport_weighted_component_value w r p.1 K u x hx h₁,
      transport_weighted_component_value w s p.2 K v y hy h₂,
      transport_weighted_component_value w t j K (-u-v) z hz h₃,transport_fullVolume_smul,
      transportMultiCenteredMass_map r s t p hp]
    unfold transportRawGrid
    dsimp only
    rw [transportCentersToNat_map r s t p hp,transportVolumeLinear_apply,transport_volume_expansion]
    simp only [transportCenterEmbedding,Function.Embedding.coeFn_mk]

    change _ = (transportMultinomialMass r s t p.1 p.2 j:ℂ)*
      (fullVolume
      (transportShift (transportP w (particleR n r)) ((p.1:ℤ)-r) (transportPhase (twoFormLower w) (particleR n r) u x))
      (transportShift (transportP w (particleR n s)) ((p.2:ℤ)-s) (transportPhase (twoFormLower w) (particleR n s) v y))
      (transportShift (transportP w (particleR n t)) (-((p.1:ℤ)-r)-((p.2:ℤ)-s)) (transportPhase (twoFormLower w) (particleR n t) (-u-v) z)) /
      (Real.sqrt (yang p.1 p.2 j):ℂ))
    rw [←hj]
    have H:=transport_volume_weight_cancel r s t p.1 p.2 j hr hs ht (by omega)
    have H' : Real.sqrt (yang p.1 p.2 j)*transportSlotScalar n r p.1*
      transportSlotScalar n s p.2*transportSlotScalar n t j=transportMultinomialMass r s t p.1 p.2 j := by simpa only [transportSlotScalar] using H
    rw [←H']
    push_cast
    field_simp [show (Real.sqrt (yang p.1 p.2 j):ℂ)≠0 by exact_mod_cast (Real.sqrt_pos.2 (yang_pos _ _ _)).ne']
    <;> ring
  · rw [mul_zero]
    have hbad:¬(p.1∈transportYSupport n r K ∧ p.2∈transportYSupport n s K ∧ j∈transportYSupport n t K):=fun h=>hgood (he.mp h)
    unfold transportWeightedComponent
    by_cases h₁:p.1∈transportYSupport n r K
    · by_cases h₂:p.2∈transportYSupport n s K
      · have h₃:j∉transportYSupport n t K:=fun h=>hbad ⟨h₁,h₂,h⟩
        rw [if_neg h₃]
        simp [transport_fullVolume_wedge,wedgeFock_zero_right]
      · rw [if_neg h₂]
        simp [transport_fullVolume_wedge,wedgeFock_zero_right,wedgeFock_zero_left]
    · rw [if_neg h₁]
      simp [transport_fullVolume_wedge,wedgeFock_zero_left]
end YangEvenCuts
