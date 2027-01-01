import YangEvenCuts.V3InitialAlpha
import YangEvenCuts.V3InitialClassActual
namespace YangEvenCuts
theorem v3Initial_class_eventual :
    ∃ r₀:ℕ,1 ≤ r₀ ∧ ∀ (r s t : ℕ), r₀ ≤ r → r ≤ s → s ≤ t →
    ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
    ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
    volume3 (r:=r) (s:=s) (t:=t) (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
    ∃ i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2)),i₀.val=0 ∧
    let f:=gradeEmbed (WithLp.ofLp y)
    let w₀:=leadingPairForm (particleR (r+s+t) s) f i₀
    let μ:=‖normalizedLower (particleR (r+s+t) s) w₀ f‖^2
    let α:=v3InitialAlpha (2*r) (2*s) v3Initialc
    0<α ∧ α≤1 ∧ 2*α≤orderedRadius ∧ IsUnit w₀ ∧
    ∀ j:ℕ,j ≤ wickJ (2*r)→
    V3TestClass (2*r) (2*s) (wickJ (2*r)) (wickM (2*r)) j (wickPhysicalTests (slotFraction (r+s+t) s) α (particleR (r+s+t) s) μ w₀) f := by
  obtain ⟨r₀,hr₀,hcut⟩:=wickInitial_eventual_cutoff
  refine ⟨r₀,hr₀,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he
  have hr':0<r:=by omega
  obtain ⟨hbig,hbig',hlarge⟩:=hcut r r hr le_rfl
  obtain ⟨i₀,hi₀⟩:=leadingPair_index_exists (2*(r+s+t)) (by omega)
  obtain ⟨hα,hα1,hαR,hu,hsmall,hHsmall⟩:=v3InitialAlpha_parameters hr' hrs hst
  refine ⟨i₀,hi₀,hα,hα1,hαR,leadingPairForm_unit _ _ _,?_⟩
  intro j hj
  push_cast at hbig hbig' hlarge
  exact v3Initial_class_actual hr' hrs hst x y z hx hy hz he i₀ hi₀ _ hα.le hu hsmall hHsmall hbig hbig' hlarge j hj


end YangEvenCuts
