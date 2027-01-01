import YangEvenCuts.WickInitialHScale
import YangEvenCuts.WickStableEndpoint

namespace YangEvenCuts
open scoped BigOperators
section

theorem wickInitial_eventual_cutoff :
    ∃ r₀:ℕ, 1 ≤ r₀ ∧ ∀ (r s : ℕ), r₀ ≤ r → r ≤ s →
      Real.exp 5≤((2*s:ℕ):ℝ) ∧ 24*Real.exp 1≤((2*s:ℕ):ℝ) ∧ 600002≤((2*s:ℕ):ℝ)^(1/1000:ℝ) := by
  obtain ⟨Q,hQ⟩:=wickStable_large_cutoff
  let a:ℕ:=⌈Real.exp 5⌉₊
  let b:ℕ:=⌈24*Real.exp 1⌉₊
  refine ⟨Q+a+b+1,by omega,?_⟩
  intro r s hr hrs
  have hq:Q≤2*s:=by omega
  have ha:a≤2*s:=by omega
  have hb:b≤2*s:=by omega
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr ha), (Nat.le_ceil _).trans (Nat.cast_le.mpr hb), (hQ _ hq).2⟩

theorem leadingPair_index_exists (d:ℕ) (hd:2≤d) :
    ∃ i₀:Fin (Module.finrank ℂ (HilbertForm d 2)),i₀.val=0 := by
  have hh:0<Module.finrank ℂ (HilbertForm d 2):=by
    rw [finrank_euclideanSpace,detIndex_card]
    exact Nat.choose_pos hd
  exact ⟨⟨0,hh⟩,rfl⟩

theorem wickInitial_b_params {r s t:ℕ} (hr:0<r) (hrs:r ≤ s) (hst:s ≤ t) :
    let b:=slotFraction (r+s+t) s
    0≤b ∧ b≤1 ∧ b^2*((2*(r+s+t):ℕ):ℝ)≤(2*s:ℕ) := by
  dsimp only
  let b:=slotFraction (r+s+t) s
  have hn:0<((r+s+t:ℕ):ℝ):=by exact_mod_cast (show 0<r+s+t by omega)
  have hpos:0≤b:=by unfold b slotFraction; positivity
  have hb:b≤1:=by
    unfold b slotFraction
    apply (div_le_one hn).2
    exact_mod_cast (show s≤r+s+t by omega)
  have he:b*((2*(r+s+t):ℕ):ℝ)=((2*s:ℕ):ℝ):=by
    unfold b slotFraction
    push_cast
    have h:(r:ℝ)+s+t≠0:=by positivity
    field_simp
  exact ⟨hpos,hb,by rw [pow_two,mul_assoc,he]; exact mul_le_of_le_one_left (by positivity) hb⟩

/-- Exact eventual entry into every initial physical test class under the
quadratic range, with the paper's fixed alpha scale. -/
theorem wickInitial_class_eventual (C₀:ℝ) (hC:0<C₀) :
    ∃ r₀:ℕ,1 ≤ r₀ ∧ ∀ (r s t : ℕ), r₀ ≤ r → r ≤ s → s ≤ t → (s:ℝ) ≤ C₀*(r:ℝ)^2 →
    ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
    ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
    volume3 (r:=r) (s:=s) (t:=t) (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
    ∃ i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2)),i₀.val=0 ∧
    let f:=gradeEmbed (WithLp.ofLp y)
    let w₀:=leadingPairForm (particleR (r+s+t) s) f i₀
    let μ:=‖normalizedLower (particleR (r+s+t) s) w₀ f‖^2
    let α:=wickInitialAlpha (2*s) (wickInitialc₀ C₀)
    0<α ∧ α≤1 ∧ 2*α≤orderedRadius ∧ IsUnit w₀ ∧
    ∀ j:ℕ,j ≤ wickJ (2*s)→
    WickTestClass (2*s) (wickJ (2*s)) (wickM (2*s)) j (wickPhysicalTests (slotFraction (r+s+t) s) α (particleR (r+s+t) s) μ w₀) f := by
  obtain ⟨r₀,hr₀,hcut⟩:=wickInitial_eventual_cutoff
  refine ⟨r₀,hr₀,?_⟩
  intro r s t hr hrs hst hs x y z hx hy hz he
  have hr':0<r:=by omega
  obtain ⟨hbig,hbig',hlarge⟩:=hcut r s hr hrs
  obtain ⟨i₀,hi₀⟩:=leadingPair_index_exists (2*(r+s+t)) (by omega)
  obtain ⟨hα,hα1,hαR,hu,hsmall,hHsmall⟩:=wickInitialAlpha_parameters hr' hrs hst C₀ hC hs
  refine ⟨i₀,hi₀,hα,hα1,hαR,leadingPairForm_unit _ _ _,?_⟩
  intro j hj
  push_cast at hbig hbig' hlarge
  exact wickInitial_class_actual hr' hrs hst x y z hx hy hz he i₀ hi₀ _ hα.le hu hsmall hHsmall hbig hbig' hlarge j hj

end
end YangEvenCuts
