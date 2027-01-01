import YangEvenCuts.InverseEventual
import YangEvenCuts.TransportInverseInputs
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem inverse_four_deficit (x ε:ℝ) (hx:0≤x) (hx1:x≤1) (hh:1-ε≤x):
    1-x^4≤4*ε:=by
  have H2:x^2≤1:=by simpa using pow_le_pow_left₀ hx hx1 2
  have H3:x^3≤1:=by simpa using pow_le_pow_left₀ hx hx1 3
  have h:(1-x)*(1+x+x^2+x^3)≤(1-x)*4:=mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith only [h,hh]

theorem transport_first_exponential_eventual (δ:ℝ) (hδ:0<δ):
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N≤r → r≤s → s≤t → 
      let n:=r+s+t
      let K:=transportK r
      let ε:=transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))
      ∀ (w:Form (2*n) 2) (X Y Z:PlaneFock n) (u:ℝ×ℝ),
        ‖X‖≤1  →  ‖Y‖≤1  →  ‖Z‖≤1  → 
        gradeProject (2*n) (2*r) X=X  →  gradeProject (2*n) (2*s) Y=Y  →  gradeProject (2*n) (2*t) Z=Z  → 
        let x₀:=transportY w r K u.1 X
        let y₀:=transportY w s K u.2 Y
        let z₀:=transportY w t K (-u.1-u.2) Z
        1-ε≤‖x₀‖  →  1-ε≤‖y₀‖  →  1-ε≤‖z₀‖  → 
        1-ε≤‖transportVolumeRandom r s t w X Y Z K u‖  → 
        ∃ (e:Frame (2*n)) (twt:Fin n → ℝ) (v:Form (2*n) 2) (T:ℝ) (ζ:ℂ),
          (∀ i,0≤twt i) ∧ (∑ i,twt i)=1 ∧ normSq v=1 ∧
          v=(∑ i,(Real.sqrt (twt i):ℂ) • wedge (e.vec (evenCoord i)) (e.vec (oddCoord i))) ∧ 0<T ∧
          (r:ℝ)/4≤T^2 ∧ T^2≤13832*(r:ℝ) ∧ ‖ζ‖=1 ∧
          (r:ℝ)*(s:ℝ)*(∑ i:Fin n,(twt i-1/(n:ℝ))^2)≤δ ∧
          ‖x₀-ζ • ((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹ • inverseExteriorExponential ((T:ℂ) • v))‖^2≤δ:=by
  have hC:0<transportSelectConstant:=by unfold transportSelectConstant transportComparisonConstant; positivity [transportPhysicalConstant_pos]
  obtain ⟨N,hN,hinputs⟩:=transport_inverse_inputs_eventual
  obtain ⟨M,hM,hinv⟩:=inverseWeighted_exp_eventual (1/4000) 3 (4*transportSelectConstant) (δ/4)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
  let d:=min (1:ℝ) (δ/4)
  have hd:0<d:=lt_min (by norm_num) (by positivity)
  obtain ⟨P,hP⟩:=pairMode_pow_cutoff (1/4000) (transportSelectConstant/d) (by norm_num) (by positivity)
  refine ⟨N+M+P+1,by omega,?_⟩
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
  obtain ⟨hx,hy,hz,hxe,hye,hze,hv,hxs,hmean,hcx,hcy,hcz⟩:=hinputs r s t (by omega) hrs hst w X Y Z u hX hY hZ hgX hgY hgZ hnx hny hnz hvol
  have hε0:0≤ε:=by unfold ε; positivity
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hεd:ε≤d:=by
    unfold ε
    rw [Real.rpow_neg hr0.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have H:transportSelectConstant/d≤(r:ℝ)^(1/4000:ℝ):=hP r (by omega)
    exact ((div_le_iff₀ hd).mp H).trans_eq (mul_comm _ _)
  have hε1:ε≤1:=hεd.trans (min_le_left _ _)
  have hεδ:ε≤δ/4:=hεd.trans (min_le_right _ _)
  have hεsq:ε^2≤δ/4:=by nlinarith only [hεδ,mul_nonneg hε0 (sub_nonneg.mpr hε1)]
  have hv1:‖transportWeightedVolume r s t x y z‖≤1:=by
    have hh:=transport_weighted_volume_bound r s t (by omega) (by omega) (by omega) x y z hxe hye hze
    rw [hx,hy,hz] at hh
    simpa using hh
  have hdef:1-‖transportWeightedVolume r s t x y z‖^4≤(4*transportSelectConstant)*(r:ℝ)^(-(1/4000:ℝ)):=by
    have HH:=inverse_four_deficit _ ε (norm_nonneg _) hv1 hv
    unfold ε at HH
    linarith only [HH]
  have hxp:InverseFixedParity 0 x:=by
    intro S hS
    apply hxe
    rw [Nat.even_iff]
    intro he
    apply hS
    simpa using he
  have hyp:InverseFixedParity 0 y:=by
    intro S hS
    apply hye
    rw [Nat.even_iff]
    intro he
    apply hS
    simpa using he
  have hsupp (S:Finset (Fin (2*n))) (hS:¬((r:ℝ)≤(S.card:ℝ)∧(S.card:ℝ)≤3*(r:ℝ))):x S=0:=by
    apply hxs S
    intro ⟨h1,h2⟩
    apply hS
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  obtain ⟨e,twt,v,T,ζ,hp,hps,hvN,hfr,hT,hlo,hhi,hζ,hdiff,hclose⟩:=
    hinv r s t (by omega) hrs hst x y z hxp hyp hx hy hz (by rw [inverseDegreeMean_eq]; exact hmean) hdef hsupp
  let G:=ζ • ((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹ • inverseExteriorExponential ((T:ℂ) • v))
  change ‖x-G‖^2≤δ/4 at hclose
  have hx0:‖x₀-x‖≤ε:=by rw [norm_sub_rev]; exact hcx
  have htri:‖x₀-G‖≤‖x₀-x‖+‖x-G‖:=by simpa only [sub_add_sub_cancel] using norm_add_le (x₀-x) (x-G)
  have hh:‖x₀-G‖^2≤δ:=by
    have h1:=pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2:=pow_le_pow_left₀ (norm_nonneg _) hx0 2
    nlinarith only [h1,h2,hεsq,hclose,sq_nonneg (‖x₀-x‖-‖x-G‖)]
  exact ⟨e,twt,v,T,ζ,hp,hps,hvN,hfr,hT,hlo,hhi,hζ,hdiff.trans (by linarith),hh⟩

end YangEvenCuts
