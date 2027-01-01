import YangEvenCuts.TransportRoundedUniform
import YangEvenCuts.TransportCenteredLocal
import YangEvenCuts.TransportRoundedBadTail
import YangEvenCuts.TransportDistributionMatching
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 600000

theorem transport_lattice_matching (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (a b c K u v:ℝ) (hK:1≤K) (ha:0<a) (hc:0<c)
    (hR:a^2=(r:ℝ)*(s+t:ℕ)/(r+s+t:ℕ)) (hS:b^2+c^2=(s:ℝ)*(r+t:ℕ)/(r+s+t:ℕ))
    (hC:a*b= -(r:ℝ)*s/(r+s+t:ℕ)) (m n:ℤ)
    (hu:1≤u) (hv:1≤v) (hum:u<(m:ℝ)) (hvn:v<(n:ℝ))
    (huK:u≤K*Real.sqrt r) (hvK:v≤K*Real.sqrt s)
    (hur:u≤(r:ℝ)/2) (hvs:v≤(s:ℝ)/2) (huvt:u+v≤(t:ℝ)/2)
    (F Z:ℤ×ℤ→ℂ) (ρ:ℝ) (hρ:0≤ρ)
    (hF:∀ p∈transportCenteredTriangle r s t,‖F p‖≤ρ)
    (hZ:∀ p∈transportRoundBox m n,‖Z p‖≤ρ)
    (he:∀ p:ℤ×ℤ, |(p.1:ℝ)|≤u → |(p.2:ℝ)|≤v → F p=Z p)
    (hδ:let B:=55*K^3/Real.sqrt r; B*Real.exp B≤1/2):
    let B:=55*K^3/Real.sqrt r
    ‖(∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*F p)-
    (∑ p∈transportRoundBox m n,(transportRoundedMass (transportGaussianMeasure a b c) m n p.1 p.2:ℂ)*Z p)‖≤
    ρ*(2*Real.exp (-u^2/(3*(r:ℝ)))+2*Real.exp (-v^2/(3*(s:ℝ)))+
       (2*Real.exp (-(u-1)^2/(2*a^2))+2*Real.exp (-(v-1)^2/(2*(b^2+c^2))))+4*(B*Real.exp B)):=by
  classical
  dsimp only at hδ ⊢
  let P:=transportCenteredTriangle r s t
  let Q:=transportRoundBox m n
  let good (p:ℤ×ℤ):Prop:=|(p.1:ℝ)|≤u ∧ |(p.2:ℝ)|≤v
  let G:=P.filter good
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs:0<s:=hr.trans_le hrs
  have ht:0<t:=hs.trans_le hst
  have hs':0<(s:ℝ):=by exact_mod_cast hs
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  have hm:0≤m:=by exact_mod_cast (show 0≤(m:ℝ) by linarith)
  have hn:0≤n:=by exact_mod_cast (show 0≤(n:ℝ) by linarith)
  have hgoodP (p:ℤ×ℤ) (hp:good p):p∈P:=by
    obtain ⟨h₁,h₂⟩:=hp
    apply transportCenteredTriangle_valid
    · exact_mod_cast (show -(r:ℝ)≤p.1 by linarith [(abs_le.mp h₁).1])
    · exact_mod_cast (show -(s:ℝ)≤p.2 by linarith [(abs_le.mp h₂).1])
    · exact_mod_cast (show (p.1:ℝ)+(p.2:ℝ)≤t by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2])
  have hgoodQ (p:ℤ×ℤ) (hp:good p):p∈Q:=by
    obtain ⟨h₁,h₂⟩:=hp
    apply (transportRoundBox_mem m n p).2
    constructor
    · exact_mod_cast (h₁.trans hum.le)
    · exact_mod_cast (h₂.trans hvn.le)
  have hG (p:ℤ×ℤ):p∈G↔good p:=by
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hgoodP p h,h⟩⟩
  have hPG:G⊆P:=Finset.filter_subset _ _
  have hQG:G⊆Q:=fun p hp=>hgoodQ p ((hG p).1 hp)
  have hbadP:P\G=P.filter (fun p=>u < |(p.1:ℝ)| ∨ v < |(p.2:ℝ)|):=by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_filter,hG,good,not_and_or,not_le]
  have hbadQ:Q\G=Q.filter (fun p=>u < |(p.1:ℝ)| ∨ v < |(p.2:ℝ)|):=by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_filter,hG,good,not_and_or,not_le]
  apply transport_distribution_matching P Q G hPG hQG
    (transportMultiCenteredMass r s t)
    (fun p=>transportRoundedMass (transportGaussianMeasure a b c) m n p.1 p.2)
    (fun p=>transportCenteredDensity r s t p.1 p.2) F Z ρ _ _ _ hρ (by positivity) hδ
  · intro p hp
    unfold transportMultiCenteredMass transportMultinomialMass
    positivity
  · exact fun p _=>transportRoundedMass_nonneg _ _ _ _ _
  · exact fun p _=>transportCenteredDensity_nonneg r s t p.1 p.2 hr'.le hs'.le ht'.le
  · exact le_of_eq (transportRoundBox_sum (transportGaussianMeasure a b c) m n hm hn)
  · rw [hbadP]
    exact transportCenteredTriangle_tail r s t hr hs ht u v (by linarith) (by linarith) hur hvs
  · rw [hbadQ]
    exact transportRoundBox_bad_tail a b c ha.ne' hc.ne' m n hm hn u v hu hv
  · exact hF
  · exact hZ
  · intro p hp
    exact he p ((hG p).1 hp).1 ((hG p).1 hp).2
  · intro p hp
    obtain ⟨hl,hj⟩:=(hG p).1 hp
    simpa only [mul_comm (transportCenteredDensity r s t p.1 p.2)] using transport_centered_local_bound r s t hr hrs hst K hK p (hl.trans huK) (hj.trans hvK)
      (hl.trans hur) (hj.trans hvs) ((abs_add_le _ _).trans ((add_le_add hl hj).trans huvt))
  · intro p hp
    obtain ⟨hl,hj⟩:=(hG p).1 hp
    have h₁: |(p.1:ℝ)|<(m:ℝ):=hl.trans_lt hum
    have h₂: |(p.2:ℝ)|<(n:ℝ):=hj.trans_lt hvn
    simpa only [mul_comm (transportCenteredDensity r s t p.1 p.2)] using transport_rounded_local_uniform r s t hr hrs hst a b c K hK ha hc hR hS hC m n p.1 p.2
      (by exact_mod_cast (abs_lt.mp h₁).1) (by exact_mod_cast (abs_lt.mp h₁).2)
      (by exact_mod_cast (abs_lt.mp h₂).1) (by exact_mod_cast (abs_lt.mp h₂).2)
      (hl.trans huK) (hj.trans hvK)
end YangEvenCuts
