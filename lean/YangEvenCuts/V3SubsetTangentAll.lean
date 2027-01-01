import YangEvenCuts.SubsetBestAll
import YangEvenCuts.SubsetTangentSectors
import YangEvenCuts.SubsetTangentAll
import YangEvenCuts.V3SubsetBestAll
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] gradeProject gradeEmbed fullVolume maxVolume frameExteriorMap
theorem v3Subset_tangent_eventual_all (η:ℝ) (hη:0<η):
    ∃ N:ℕ,1≤N ∧ ∀ r s t:ℕ,N≤r → r≤s → s≤t →
      let n:=r+s+t
      ∀ (xIn:HilbertForm (2*n) (2*r)) (yIn:HilbertForm (2*n) (2*s)) (zIn:HilbertForm (2*n) (2*t)),
      ‖xIn‖=1 → ‖yIn‖=1 → ‖zIn‖=1 →
      volume3 (WithLp.ofLp xIn) (WithLp.ofLp yIn) (WithLp.ofLp zIn)=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) →
      ∃ (x y z:PlaneFock n) (e:Frame (2*n)) (u:Fin n→ℝ) (v:Form (2*n) 2) (ξ:ℂ),
        ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧
        gradeProject (2*n) (2*r) x=x ∧ gradeProject (2*n) (2*s) y=y ∧ gradeProject (2*n) (2*t) z=z ∧
        fullVolume x y z=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) ∧
        u∈subsetBestWeights n r ∧ IsUnit v ∧
        v=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (u i))) ∧
        (r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) u≤η ∧
        ‖ξ‖=1 ∧ ‖x-ξ • gradeEmbed (Q v r)‖≤η ∧
        0<‖Inner.inner ℂ (gradeEmbed (Q v r)) x‖ ∧
        (∀ w:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF v (r-1)) (gradeEmbed w))
          (x-(Inner.inner ℂ (gradeEmbed (Q v r)) x) • gradeEmbed (Q v r))=0) ∧
        (∀ (M:Finset (Fin (2*n))) (w:Form (2*n) 2),Inner.inner ℂ
          (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (u i))) (r-1)) (gradeEmbed w))
          (subsetSector M (frameExteriorMap (inverseModeFrame e)
            (x-(Inner.inner ℂ (gradeEmbed (Q v r)) x) • gradeEmbed (Q v r))))=0) ∧
        x=gradeEmbed (WithLp.ofLp xIn) ∧ y=gradeEmbed (WithLp.ofLp yIn) ∧ z=gradeEmbed (WithLp.ofLp zIn):=by
  obtain ⟨N,hN,H⟩:=v3Subset_best_eventual_all η hη
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst
  dsimp only
  intro xIn yIn zIn hxIn hyIn hzIn hvolIn
  obtain ⟨x,y,z,e,u,v,ξ,hx,hy,hz,hgx,hgy,hgz,hmax,hu,hV,hve,hdev,hξ,hclose,hα,hopt,hxeq,hyeq,hzeq⟩:=H r s t hr hrs hst xIn yIn zIn hxIn hyIn hzIn hvolIn
  let n:=r+s+t
  have hr1:1≤r:=by omega
  have hn:0<‖subsetPowerF v r‖:=by
    by_contra! h
    have h0:‖subsetPowerF v r‖=0:=le_antisymm h (norm_nonneg _)
    have hq:gradeEmbed (Q v r)=0:=by rw [subsetPowerF_Q,norm_eq_zero.mp h0,smul_zero]
    rw [hq,inner_zero_left,norm_zero] at hα
    exact (lt_irrefl _ hα)
  have htangent:=subsetTangent_orthogonal r hr1 v x hn hα hopt
  refine ⟨x,y,z,e,u,v,ξ,hx,hy,hz,hgx,hgy,hgz,hmax,hu,hV,hve,hdev,hξ,hclose,hα,htangent,?_,hxeq,hyeq,hzeq⟩
  let R:=x-(Inner.inner ℂ (gradeEmbed (Q v r)) x) • gradeEmbed (Q v r)
  let X:=frameExteriorMap (inverseModeFrame e) R
  have hR:frameExteriorMap e X=R:=inverseModeFrame_inverse e R
  have hcoord:∀ w:Form (2*n) 2,Inner.inner ℂ
      (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (u i))) (r-1)) (gradeEmbed w)) X=0:=by
    intro w
    rw [←frameExteriorMap_inner e,frameExteriorMap_wedge,hR,←frameExteriorForm_embed]
    have Hpow:frameExteriorMap e (subsetPowerF (inversePairForm (fun i=>Real.sqrt (u i))) (r-1))=subsetPowerF v (r-1):=by
      unfold subsetPowerF
      rw [←inverseFrame_twoPower_embed,←hve]
    rw [Hpow]
    exact htangent (frameExteriorForm e w)
  exact subsetTangent_sector u (r-1) X hcoord

end YangEvenCuts
