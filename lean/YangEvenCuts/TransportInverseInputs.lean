import YangEvenCuts.TransportNormalize
namespace YangEvenCuts
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

theorem transport_select_small :∃ N:ℕ,1≤N ∧ ∀ r:ℕ,N≤r →
    transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))≤1/2:=by
  have hC:0<transportSelectConstant:=by unfold transportSelectConstant transportComparisonConstant; positivity [transportPhysicalConstant_pos]
  obtain ⟨N,hN⟩:=pairMode_pow_cutoff (1/4000) (2*transportSelectConstant) (by norm_num) (by positivity)
  refine ⟨N+1,by omega,?_⟩
  intro r hr
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  rw [Real.rpow_neg hr0.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [hN r (by omega)]

attribute [local irreducible] transportY transportNormalize gradeProject transportWeightedVolume transportVolumeRandom in
theorem transport_inverse_inputs_eventual:
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N ≤ r → r ≤ s → s ≤ t →
      let n:=r+s+t
      let K:=transportK r
      let ε:=transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))
      ∀ (w:Form (2*n) 2) (X Y Z:PlaneFock n) (u:ℝ×ℝ),
        ‖X‖≤1 → ‖Y‖≤1 → ‖Z‖≤1 →
        gradeProject (2*n) (2*r) X=X → gradeProject (2*n) (2*s) Y=Y → gradeProject (2*n) (2*t) Z=Z →
        let x₀:=transportY w r K u.1 X
        let y₀:=transportY w s K u.2 Y
        let z₀:=transportY w t K (-u.1-u.2) Z
        1-ε≤‖x₀‖ → 1-ε≤‖y₀‖ → 1-ε≤‖z₀‖ →
        1-ε≤‖transportVolumeRandom r s t w X Y Z K u‖ →
        let x:=transportNormalize x₀
        let y:=transportNormalize y₀
        let z:=transportNormalize z₀
        ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧ IsEvenFock x ∧ IsEvenFock y ∧ IsEvenFock z ∧
        1-ε≤‖transportWeightedVolume r s t x y z‖ ∧
        (∀ S:Finset (Fin (2*n)),¬(r≤S.card ∧ S.card≤3*r)→x S=0) ∧
        transportOrdinaryDegreeMean y≤3*(s:ℝ) ∧ ‖x-x₀‖≤ε ∧ ‖y-y₀‖≤ε ∧ ‖z-z₀‖≤ε:=by
  obtain ⟨N,hN,hsmall⟩:=transport_select_small
  obtain ⟨M,hM,hsupport⟩:=transportY_support_eventual
  refine ⟨N+M+1,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  let n:=r+s+t
  let K:=transportK r
  let ε:=transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))
  intro w X Y Z u hX hY hZ hgX hgY hgZ hnx hny hnz hvol
  let x₀:=transportY w r K u.1 X
  let y₀:=transportY w s K u.2 Y
  let z₀:=transportY w t K (-u.1-u.2) Z
  let x:=transportNormalize x₀
  let y:=transportNormalize y₀
  let z:=transportNormalize z₀
  have he:ε≤1/2:=hsmall r (by omega)
  have hx:0<‖x₀‖:=by change 1-ε≤‖x₀‖ at hnx; linarith
  have hy:0<‖y₀‖:=by change 1-ε≤‖y₀‖ at hny; linarith
  have hz:0<‖z₀‖:=by change 1-ε≤‖z₀‖ at hnz; linarith
  have hx1:‖x₀‖≤1:=transportY_norm w r (by omega) K u.1 X hgX hX
  have hy1:‖y₀‖≤1:=transportY_norm w s (by omega) K u.2 Y hgY hY
  have hz1:‖z₀‖≤1:=transportY_norm w t (by omega) K (-u.1-u.2) Z hgZ hZ
  have hxU:‖x‖=1:=transportNormalize_norm x₀ hx
  have hyU:‖y‖=1:=transportNormalize_norm y₀ hy
  have hzU:‖z‖=1:=transportNormalize_norm z₀ hz
  have hxe:IsEvenFock x:=transportNormalize_even x₀ (transportY_even w r K u.1 X hgX)
  have hye:IsEvenFock y:=transportNormalize_even y₀ (transportY_even w s K u.2 Y hgY)
  have hze:IsEvenFock z:=transportNormalize_even z₀ (transportY_even w t K (-u.1-u.2) Z hgZ)
  have hv:1-ε≤‖transportWeightedVolume r s t x y z‖:=by
    unfold transportVolumeRandom at hvol
    exact hvol.trans (transportNormalize_volume r s t x₀ y₀ z₀ hx hy hz hx1 hy1 hz1)
  have hxs (S:Finset (Fin (2*n))) (hS:¬(r≤S.card ∧ S.card≤3*r)):x S=0:=
    transportNormalize_support x₀ S (hsupport r n r (by omega) le_rfl (by omega) w u.1 X hgX S hS)
  have hys (S:Finset (Fin (2*n))) (hS:3*s<S.card):y S=0:=
    transportNormalize_support y₀ S (hsupport r n s (by omega) hrs (by omega) w u.2 Y hgY S (by omega))
  have hmean:=transportOrdinaryDegreeMean_bound y (3*s) hys
  rw [hyU,one_pow,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hmean
  refine ⟨hxU,hyU,hzU,hxe,hye,hze,hv,hxs,hmean,?_,?_,?_⟩
  · change ‖transportNormalize x₀-x₀‖≤ε
    rw [transportNormalize_close x₀ hx hx1]
    linarith only [hnx]
  · change ‖transportNormalize y₀-y₀‖≤ε
    rw [transportNormalize_close y₀ hy hy1]
    linarith only [hny]
  · change ‖transportNormalize z₀-z₀‖≤ε
    rw [transportNormalize_close z₀ hz hz1]
    linarith only [hnz]
end YangEvenCuts
