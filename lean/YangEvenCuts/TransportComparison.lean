import YangEvenCuts.TransportPhysicalEstimate
import YangEvenCuts.TransportProjectionError
import YangEvenCuts.PairCentralEventual
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem transportRho_le_max (r s t:ℕ) (K:ℝ) (hK:0≤K):
    transportRho r s t≤transportRhoMax r s t K hK:=by
  have h:=transportRhoMax_bound r s t K hK (0,0) (transportNeighbors_zero r s t K hK)
  simpa [transportNeighborValue,transportCentersToNat] using h

theorem transport_random_expectation_norm (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K a b c:ℝ)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z) (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1):
    ‖∫ u,transportVolumeRandom r s t w x y z K u ∂transportGaussianMeasure a b c‖≤1:=by
  have hi:=transport_volume_random_integrable r s t hr hs ht w x y z K a b c hx hy hz
  apply (norm_integral_le_integral_norm _).trans
  calc
    _≤∫ u,(1:ℝ) ∂transportGaussianMeasure a b c:=
      integral_mono hi.norm (integrable_const _) (fun u=>transport_volume_random_norm r s t hr hs ht w x y z K u hx hy hz hnx hny hnz)
    _=1:=by simp [measureReal_def]

noncomputable def transportComparisonConstant:ℝ:=transportPhysicalConstant+6

attribute [local irreducible] pairCentralUnit pairCentralProj twoFormLower gradeProject gradeEmbed fullVolume transportVolumeRandom transportRhoMax transportGaussianMeasure maxVolume yang in
theorem transport_comparison_eventual (C₀:ℝ) (hC:0<C₀):
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N≤r → r≤s → s≤t → (s:ℝ)≤C₀*(r:ℝ)^2 →
      ∀ hK:0≤transportK r,
        transportRho r s t≤1+transportComparisonConstant*(r:ℝ)^(-(1/4000:ℝ))*transportRhoMax r s t (transportK r) hK:=by
  obtain ⟨N,hN,he⟩:=transport_physical_estimate_eventual
  obtain ⟨M,hM,hproj⟩:=pairCentral_eventual C₀ 1 hC (by norm_num)
  refine ⟨N+M+1,by omega,?_⟩
  intro r s t hr hrs hst hs hK
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let K:=transportK r
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let a:=Real.sqrt R
  let b:=transportCorr r s t*Real.sqrt S
  let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
  let ρ:=transportRho r s t
  let ρmax:=transportRhoMax r s t K hK
  let D:=Real.sqrt (yang r s t)
  have hD:0<D:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hr0:0<r:=by omega
  obtain ⟨x,y,z,hx,hy,hz,hvol⟩:=maximizing_positive_phase r s t
  obtain ⟨w,hw,hpr⟩:=hproj r s t (by omega) hrs hst hs x y z hx hy hz hvol
  let x₀:=gradeEmbed (WithLp.ofLp x)
  let y₀:=gradeEmbed (WithLp.ofLp y)
  let z₀:=gradeEmbed (WithLp.ofLp z)
  let X:=pairCentralUnit (twoFormLower w) R eps x₀
  let Y:=pairCentralUnit (twoFormLower w) S eps y₀
  let Z:=pairCentralUnit (twoFormLower w) T eps z₀
  have hpr₁:‖X‖=1 ∧ pairCentralProj (twoFormLower w) R eps X=X ∧ ‖X-x₀‖≤2*(r:ℝ)^(-(1:ℝ)):=hpr 0
  have hpr₂:‖Y‖=1 ∧ pairCentralProj (twoFormLower w) S eps Y=Y ∧ ‖Y-y₀‖≤2*(r:ℝ)^(-(1:ℝ)):=hpr 1
  have hpr₃:‖Z‖=1 ∧ pairCentralProj (twoFormLower w) T eps Z=Z ∧ ‖Z-z₀‖≤2*(r:ℝ)^(-(1:ℝ)):=hpr 2
  obtain ⟨X',hX'⟩:=pairCentralUnit_grade w R eps x
  obtain ⟨Y',hY'⟩:=pairCentralUnit_grade w S eps y
  obtain ⟨Z',hZ'⟩:=pairCentralUnit_grade w T eps z
  have hX:gradeProject (2*n) (2*r) X=X:=by rw [show X=gradeEmbed X' from hX'.symm,gradeProject_fix]
  have hY:gradeProject (2*n) (2*s) Y=Y:=by rw [show Y=gradeEmbed Y' from hY'.symm,gradeProject_fix]
  have hZ:gradeProject (2*n) (2*t) Z=Z:=by rw [show Z=gradeEmbed Z' from hZ'.symm,gradeProject_fix]
  have hnx:‖x₀‖≤1:=(physicalSlot_norm x y z hx hy hz 0).le
  have hny:‖y₀‖≤1:=(physicalSlot_norm x y z hx hy hz 1).le
  have hnz:‖z₀‖≤1:=(physicalSlot_norm x y z hx hy hz 2).le
  have herr:=transport_volume_projection_error (d:=2*n) (k:=2*r) (l:=2*s) (m:=2*t)
    (by omega) (by omega) (by omega) x₀ y₀ z₀ X Y Z
    (gradeProject_fix _) (gradeProject_fix _) (gradeProject_fix _) hX hY hZ
    hnx hny hnz hpr₁.1.le hpr₂.1.le hpr₃.1.le (2*(r:ℝ)^(-(1:ℝ))) (by positivity) hpr₁.2.2 hpr₂.2.2 hpr₃.2.2
  let E:=∫ u,transportVolumeRandom r s t w X Y Z K u ∂transportGaussianMeasure a b c
  have htransport:‖E-fullVolume X Y Z/(D:ℂ)‖≤transportPhysicalConstant*ρmax*(r:ℝ)^(-(1/4000:ℝ)):=
    he r s t (by omega) hrs hst hK w X Y Z hw hX hY hZ hpr₁.2.1 hpr₂.2.1 hpr₃.2.1 hpr₁.1.le hpr₂.1.le hpr₃.1.le
  have hE:‖E‖≤1:=transport_random_expectation_norm r s t hr0 (by omega) (by omega) w X Y Z K a b c hX hY hZ hpr₁.1.le hpr₂.1.le hpr₃.1.le
  have hv:fullVolume x₀ y₀ z₀=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ):=by
    rw [←volume3_fullVolume]; exact hvol
  have hvρ:fullVolume x₀ y₀ z₀/(D:ℂ)=(ρ:ℂ):=by rw [hv]; unfold ρ D transportRho; push_cast; rfl
  have hprojection:‖fullVolume X Y Z/(D:ℂ)-(ρ:ℂ)‖≤6*(r:ℝ)^(-(1:ℝ))*ρ:=by
    rw [←hvρ,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
    apply (div_le_iff₀ hD).2
    have hρform:ρ=maxVolume (2*n) (2*r) (2*s) (2*t)/D:=rfl
    rw [hρform]
    calc
      _≤3*(2*(r:ℝ)^(-(1:ℝ)))*maxVolume (2*n) (2*r) (2*s) (2*t):=herr
      _= _:=by field_simp [hD.ne'] <;> ring
  have hρ:0≤ρ:=(by norm_num:0≤(1:ℝ)).trans (transportRho_one_le r s t)
  have hmax:ρ≤ρmax:=transportRho_le_max r s t K hK
  have hpow:(r:ℝ)^(-(1:ℝ))≤(r:ℝ)^(-(1/4000:ℝ)):=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤r by omega)) (by norm_num)
  have hprojection':‖fullVolume X Y Z/(D:ℂ)-(ρ:ℂ)‖≤6*(r:ℝ)^(-(1/4000:ℝ))*ρmax:=
    hprojection.trans (by gcongr)
  have hdiff:‖E-(ρ:ℂ)‖≤transportComparisonConstant*(r:ℝ)^(-(1/4000:ℝ))*ρmax:=by
    have hh:=dist_triangle E (fullVolume X Y Z/(D:ℂ)) (ρ:ℂ)
    simp only [dist_eq_norm] at hh
    apply hh.trans
    apply (add_le_add htransport hprojection').trans
    unfold transportComparisonConstant
    ring_nf
    rfl
  have htri:=norm_add_le E ((ρ:ℂ)-E)
  rw [show E+((ρ:ℂ)-E)=(ρ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ,norm_sub_rev] at htri
  exact htri.trans (add_le_add hE hdiff)
end YangEvenCuts
