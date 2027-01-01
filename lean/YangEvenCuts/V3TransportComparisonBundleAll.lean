import YangEvenCuts.TransportComparison
import YangEvenCuts.TransportComparisonBundleAll
import YangEvenCuts.V3PairCentralEventual
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] pairCentralUnit pairCentralProj twoFormLower gradeProject gradeEmbed fullVolume transportVolumeRandom transportRhoMax transportGaussianMeasure maxVolume yang in
theorem v3Transport_comparison_bundle_eventual_all :
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N≤r → r≤s → s≤t →
      ∀ hK:0≤transportK r,
      let n:=r+s+t
      let R:=particleR n r
      let S:=particleR n s
      let T:=particleR n t
      let K:=transportK r
      let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
      let a:=Real.sqrt R
      let b:=transportCorr r s t*Real.sqrt S
      let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
      ∀ (xIn:HilbertForm (2*n) (2*r)) (yIn:HilbertForm (2*n) (2*s)) (zIn:HilbertForm (2*n) (2*t)),
      ‖xIn‖=1 → ‖yIn‖=1 → ‖zIn‖=1 →
      volume3 (WithLp.ofLp xIn) (WithLp.ofLp yIn) (WithLp.ofLp zIn)=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) →
      ∃ (w:Form (2*n) 2) (X Y Z x₀ y₀ z₀:PlaneFock n),
        IsUnit w ∧ ‖x₀‖=1 ∧ ‖y₀‖=1 ∧ ‖z₀‖=1 ∧
        gradeProject (2*n) (2*r) x₀=x₀ ∧ gradeProject (2*n) (2*s) y₀=y₀ ∧ gradeProject (2*n) (2*t) z₀=z₀ ∧
        fullVolume x₀ y₀ z₀=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) ∧
        X=pairCentralUnit (twoFormLower w) R eps x₀ ∧ Y=pairCentralUnit (twoFormLower w) S eps y₀ ∧ Z=pairCentralUnit (twoFormLower w) T eps z₀ ∧
        ‖X‖=1 ∧ ‖Y‖=1 ∧ ‖Z‖=1 ∧
        gradeProject (2*n) (2*r) X=X ∧ gradeProject (2*n) (2*s) Y=Y ∧ gradeProject (2*n) (2*t) Z=Z ∧
        pairCentralProj (twoFormLower w) R eps X=X ∧ pairCentralProj (twoFormLower w) S eps Y=Y ∧ pairCentralProj (twoFormLower w) T eps Z=Z ∧
        ‖X-x₀‖≤2*(r:ℝ)^(-(1:ℝ)) ∧ ‖Y-y₀‖≤2*(r:ℝ)^(-(1:ℝ)) ∧ ‖Z-z₀‖≤2*(r:ℝ)^(-(1:ℝ)) ∧
        ‖(∫ u,transportVolumeRandom r s t w X Y Z K u ∂transportGaussianMeasure a b c)-(transportRho r s t:ℂ)‖≤
          transportComparisonConstant*(r:ℝ)^(-(1/4000:ℝ))*transportRhoMax r s t K hK ∧
        x₀=gradeEmbed (WithLp.ofLp xIn) ∧ y₀=gradeEmbed (WithLp.ofLp yIn) ∧ z₀=gradeEmbed (WithLp.ofLp zIn):=by
  obtain ⟨N,hN,he⟩:=transport_physical_estimate_eventual
  obtain ⟨M,hM,hproj⟩:=v3PairCentral_eventual 1 (by norm_num)
  refine ⟨N+M+1,by omega,?_⟩
  intro r s t hr hrs hst hK
  dsimp only
  intro x y z hx hy hz hvol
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
  obtain ⟨w,hw,hpr⟩:=hproj r s t (by omega) hrs hst x y z hx hy hz hvol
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
  exact ⟨w,X,Y,Z,x₀,y₀,z₀,hw,physicalSlot_norm x y z hx hy hz 0,physicalSlot_norm x y z hx hy hz 1,physicalSlot_norm x y z hx hy hz 2,
    gradeProject_fix _,gradeProject_fix _,gradeProject_fix _,hv,rfl,rfl,rfl,hpr₁.1,hpr₂.1,hpr₃.1,hX,hY,hZ,hpr₁.2.1,hpr₂.2.1,hpr₃.2.1,
    hpr₁.2.2,hpr₂.2.2,hpr₃.2.2,hdiff,rfl,rfl,rfl⟩
end YangEvenCuts
