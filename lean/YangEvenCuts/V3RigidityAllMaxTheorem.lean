import YangEvenCuts.RigiditySeparatedSequence
import YangEvenCuts.RigidityAllMaxTheorem
import YangEvenCuts.V3RigidityBadSequence
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem v3Rigidity_all_max :v3RigidityAllMax:=by
  by_contra Hbad
  obtain ⟨r,s,t,H,⟨U⟩⟩:=v3Rigidity_bad_sequence Hbad
  let lam:=fun i=>(r i:ℝ)/(s i:ℝ)
  have hLam0:∀ i,0≤lam i:=by intro i; unfold lam; positivity
  have hLam1:∀ i,lam i≤1:=by
    intro i
    have Hi:=H i
    unfold lam
    exact (div_le_one (by exact_mod_cast (show 0<s i by omega))).mpr (by exact_mod_cast Hi.2.1)
  by_cases Hfreq:∃ δ:ℝ,0<δ ∧ ∃ᶠ i in atTop,δ≤lam i
  · obtain ⟨δ,hδ,hfreq⟩:=Hfreq
    obtain ⟨φ,hφ,hrel⟩:=extraction_of_frequently_atTop hfreq
    let R:=r∘φ
    let S:=s∘φ
    let T:=t∘φ
    let W:(i:ℕ)→RigidityBadDatum (R i) (S i) (T i) (rigidityEta i):=
      fun i=>(U (φ i)).weaken (rigidity_eta_antitone (hφ.id_le i))
    have H' (i:ℕ):i+2≤R i∧R i≤S i∧S i≤T i:=by
      have Hi:=H (φ i)
      exact ⟨(Nat.add_le_add_right (hφ.id_le i) 2).trans Hi.1,Hi.2⟩
    have hδ1:δ≤1:=(hrel 0).trans (hLam1 (φ 0))
    have Hrel (i:ℕ):δ*(S i:ℝ)≤R i:=
      (le_div_iff₀ (by exact_mod_cast (show 0<S i by have Hi:=H' i; omega))).mp (hrel i)
    exact rigidity_comparable_seq_impossible R S T H' W δ hδ hδ1 Hrel
  · push Not at Hfreq
    have HL:=rigidity_nonnegative_ratio_limit lam hLam0 (fun δ hδ=>not_frequently.mpr ((Hfreq δ hδ).mono (fun i hi=>not_le.mpr hi)))
    let R:=fun i=>r (i+1)
    let S:=fun i=>s (i+1)
    let T:=fun i=>t (i+1)
    let W:(i:ℕ)→RigidityBadDatum (R i) (S i) (T i) (rigidityEta i):=
      fun i=>(U (i+1)).weaken (rigidity_eta_antitone (by omega))
    have H' (i:ℕ):i+2≤R i∧R i≤S i∧S i≤T i:=by
      have Hi:=H (i+1)
      exact ⟨(show i+2 ≤ i+1+2 by omega).trans Hi.1,Hi.2⟩
    have Hoff:∀ i,‖rigidityOff (W i).X‖≤1/2:=by
      intro i
      apply (U (i+1)).hOff.trans
      try unfold rigidityEta
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have HL':Tendsto (fun i=>(R i:ℝ)/(S i:ℝ)) atTop (𝓝 0):=HL.comp (tendsto_add_atTop_nat 1)
    exact rigidity_separated_seq_impossible R S T H' W Hoff HL'

end YangEvenCuts
