import YangEvenCuts.WickPrimitiveBound
import YangEvenCuts.WickFullInduction
import YangEvenCuts.PairOccupationActual
import YangEvenCuts.WickTestRMSScale

namespace YangEvenCuts
open scoped BigOperators
section

theorem wickJ_quarter {q:ℕ} (hq:2 ≤ q) (hlarge:600002 ≤ (q:ℝ)^(1/1000:ℝ)) :
    (wickJ q:ℝ) ≤ (q:ℝ)/4:=by
  have hq1:1 ≤ (q:ℝ):=by exact_mod_cast (show 1 ≤ q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hh:(wickJ q:ℝ) ≤ (q:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have h4:4 ≤ (q:ℝ)^(1/1000:ℝ):=by linarith
  have hb:4*(wickJ q:ℝ) ≤ (q:ℝ):=by
    calc
      _  ≤  (q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ):=mul_le_mul h4 hh (by positivity) (by positivity)
      _ = (q:ℝ)^(2/1000:ℝ):=by rw [←Real.rpow_add hq0]; norm_num
      _  ≤  (q:ℝ)^1:=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = _:=Real.rpow_one _
  linarith

theorem wickMiddle_parameter_eq {r s t:ℕ} (hr:0<r) :
    let b:=slotFraction (r+s+t) s
    b*((2*(r+s+t):ℕ):ℝ)=((2*s:ℕ):ℝ)  ∧ 
    2*particleR (r+s+t) s=b*(1-b)*((2*(r+s+t):ℕ):ℝ) := by
  dsimp only
  unfold slotFraction particleR
  push_cast
  have h:(r:ℝ)+s+t≠0:=by positivity
  constructor <;> field_simp <;> ring

theorem wickPrimitive_bound_eventual (C₀:ℝ) (hC:0<C₀) :
    ∃ r₀:ℕ,1 ≤ r₀  ∧  ∀ (r s t:ℕ),r₀ ≤ r → r ≤ s → s ≤ t → (s:ℝ) ≤ C₀*(r:ℝ)^2 → 
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 → 
      volume3 (r:=r) (s:=s) (t:=t) (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) → 
      ∃ i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2)), i₀.val=0  ∧ 
      let f:=WithLp.ofLp y
      let w₀:=leadingPairForm (particleR (r+s+t) s) (gradeEmbed f) i₀
      let μ:=‖normalizedLower (particleR (r+s+t) s) w₀ (gradeEmbed f)‖^2
      ∀ j:ℕ,1 ≤ j → j ≤ wickJ (2*s) → 
      ‖primitiveProjection (2*(r+s+t)) j (primitiveGramPower f j)‖^2 ≤ 
        (2*particleR (r+s+t) s*wickTau (2*s:ℕ) μ)^j/(j.factorial:ℝ) := by
  obtain ⟨r₁,hr₁,hclass⟩:=wickInitial_class_eventual C₀ hC
  obtain ⟨r₂,hr₂,hcut⟩:=wickInitial_eventual_cutoff
  obtain ⟨Q,hQ⟩:=wickInitial_rms_eventual (wickInitialc₀ C₀) 100 (wickInitialc₀_pos C₀) (by norm_num)
  refine ⟨r₁+r₂+Q,by omega,?_⟩
  intro r s t hr hrs hst hs x y z hx hy hz he
  have hr0:0<r:=by omega
  obtain ⟨i₀,hi₀,hα,hα',hαR,hw,hclass'⟩:=hclass r s t (by omega) hrs hst hs x y z hx hy hz he
  obtain ⟨_,_,hlarge⟩:=hcut r s (by omega) hrs
  refine ⟨i₀,hi₀,?_⟩
  dsimp only
  let n:=r+s+t
  let q:=2*s
  let f:Form (2*n) q:=WithLp.ofLp y
  let b:=slotFraction n s
  let S:=particleR n s
  let w:=leadingPairForm S (gradeEmbed f) i₀
  let μ:=‖normalizedLower S w (gradeEmbed f)‖^2
  let α:=wickInitialAlpha q (wickInitialc₀ C₀)
  let B:=2*S*wickTau q μ
  have hq:2 ≤ q:=by unfold q; omega
  have hf:IsUnit f:=by unfold IsUnit f; rw [←hilbertForm_normSq,hy,one_pow]
  have hf1:‖gradeEmbed f‖=1:=by have h:=gradeEmbed_norm f; rw [show normSq f=1 from hf] at h; nlinarith [norm_nonneg (gradeEmbed f)]
  have hμ:0 ≤ μ:=by unfold μ; positivity
  have hμ2:μ ≤ 2:=leadingPair_mu_le_two hr0 hrs hst f hf i₀
  obtain ⟨hS1,hS2⟩:=particleR_middle_bounds hr0 hrs hst
  obtain ⟨hb,hb',hd⟩:=wickInitial_b_params hr0 hrs hst
  obtain ⟨hbd,hS⟩:=wickMiddle_parameter_eq (s:=s) (t:=t) hr0
  have hd' : b^2*(2*(n:ℝ))≤q:=by simpa only [b,n,q,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hd
  have hbd' : b*(2*(n:ℝ))=q:=by simpa only [b,n,q,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hbd
  have hS' : 2*S=b*(1-b)*(2*(n:ℝ)):=by simpa only [b,S,n,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hS
  have hD:=hQ q (by unfold q; omega)
  obtain ⟨hBq,hBupper⟩:=wickB_bounds (show 1 ≤ (q:ℝ) by exact_mod_cast (show 1 ≤ q by omega)) hS1 hS2 hμ hμ2
  have hB:(wickJ q:ℝ) ≤ B:=(wickJ_quarter hq hlarge).trans hBq
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  intro j hj hjJ
  have hJ:1 ≤ wickJ q:=(wickStableNumeric hq hlarge).1
  have hW:=wickPhysical_full_induction b B α S μ w hq hlarge hb hb' hd' hbd' hS' hα hα' hαR hB hBq hBupper rfl hS1 hS2 hμ hμ2 hD hw
      j hj hjJ (gradeEmbed f) (hclass' j hjJ) (2*j) le_rfl
  have hjq:j ≤ q:=by
    change j ≤ wickJ q at hjJ
    have :=(wickStableNumeric hq hlarge).2.1
    omega
  exact wickPrimitive_bound_power b B hB0 (wickJ q) hJ f hf1 hjq hW

end
end YangEvenCuts
