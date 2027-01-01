import YangEvenCuts.PairCentralCutoff
import YangEvenCuts.PairCentralEventual
import YangEvenCuts.V3PairModeRecovery
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem v3PairCentral_eventual (A:ℝ) (hA:1 ≤ A) :
    ∃ N:ℕ,1 ≤ N  ∧  ∀ (r s t:ℕ),N ≤ r → r ≤ s → s ≤ t → 
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 → 
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) → 
      ∃ w:Form (2*(r+s+t)) 2, IsUnit w  ∧ 
      ∀ j:Fin 3, let R:=physicalSlotR (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t) j
        let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
        let f:=physicalSlot x y z j
        let v:=pairCentralUnit (twoFormLower w) R eps f
        ‖v‖=1  ∧  pairCentralProj (twoFormLower w) R eps v=v  ∧  ‖v-f‖ ≤ 2*(r:ℝ)^(-A) := by
  obtain ⟨N₁,_,hmode⟩:=v3PairMode_middle_eventual
  obtain ⟨N₂,_,hcut⟩:=pairCentral_cutoff
  obtain ⟨N₃,hnum⟩:=pairCentral_tail_numeric A (1/(88*concentrationConstant)) hA (by have := concentrationConstant_pos; positivity)
  refine ⟨N₁+N₂+N₃+2,by omega,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he
  have hr0:0<r:=by omega
  obtain ⟨w,hw,hm⟩:=hmode r s t (by omega) hrs hst x y z hx hy hz he
  refine ⟨w,hw,?_⟩
  intro j
  have he':(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
    simpa using congrArg Complex.re he
  obtain ⟨_,hc,hi⟩:=hcut r (by omega)
  have hcenter:|physicalCenter w (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t) x y z-1| ≤ (r:ℝ)^(-(1/1200:ℝ))/8:=
    (pairCentral_center_rate hr0 hrs hst x y z hx hy hz he' w hw hm).trans hc
  have ht:=pairCentral_actual_tail hr0 hrs hst x y z hx hy hz he' w hw hcenter j ((pairCentral_Rinv hr0 hrs hst j).trans hi)
  have ht':‖physicalSlot x y z j-pairCentralProj (twoFormLower w) (physicalSlotR (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t) j) ((r:ℝ)^(-(1/1200:ℝ))) (physicalSlot x y z j)‖^2 ≤ ((r:ℝ)^(-A))^2:=by
    apply ht.trans
    have hp:((r:ℝ)^(-A))^2=(r:ℝ)^(-2*A):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (show 0 ≤ (r:ℝ) by positivity)]
      congr 1
      norm_num <;> ring
    rw [hp]
    exact hnum r (by omega)
  exact pairCentralUnit_spec _ _ _ _ _ (physicalSlot_norm x y z hx hy hz j) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1<r by omega)) (by linarith)) ht'

end YangEvenCuts
