import YangEvenCuts.TransportWeightedTerm
import YangEvenCuts.TransportRawExpectation
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

noncomputable def transportVolumeRandom (r s t:ℕ) (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t))
    (K:ℝ) (u:ℝ×ℝ):ℂ:=
  transportWeightedVolume r s t (transportY w r K u.1 x) (transportY w s K u.2 y) (transportY w t K (-u.1-u.2) z)

theorem transport_volume_random_sum (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K:ℝ)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z) (u:ℝ×ℝ):
    transportVolumeRandom r s t w x y z K u=
      ∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*
        transportTruncatedGrid w x y z r s t K (transportCharacter u) p:=by
  obtain ⟨u,v⟩:=u
  unfold transportVolumeRandom
  rw [transport_weighted_volume_expansion w r s t K u v (-u-v) x y z hx hy hz,transportCenteredTriangle,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p hp
  exact transport_weighted_term r s t hr hs ht w x y z K u v hx hy hz p hp

theorem transport_volume_random_integrable (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K a b c:ℝ)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z):
    Integrable (transportVolumeRandom r s t w x y z K) (transportGaussianMeasure a b c):=by
  have he:=funext (transport_volume_random_sum r s t hr hs ht w x y z K hx hy hz)
  rw [he]
  exact integrable_finsetSum _ (fun p _=>(transport_raw_character_integrable w x y z r s t K a b c p).const_mul _)

theorem transport_volume_actual_expectation (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K a b c:ℝ)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z):
    (∫ u,transportVolumeRandom r s t w x y z K u ∂transportGaussianMeasure a b c)=
      ∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*
      transportTruncatedGrid w x y z r s t K (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1) p:=by
  simp_rw [transport_volume_random_sum r s t hr hs ht w x y z K hx hy hz]
  rw [integral_finsetSum _ (fun p _=>(transport_raw_character_integrable w x y z r s t K a b c p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_const_mul,transport_raw_character_expectation]

theorem transport_volume_random_norm (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K:ℝ) (u:ℝ×ℝ)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z) (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1):
    ‖transportVolumeRandom r s t w x y z K u‖≤1:=by
  unfold transportVolumeRandom
  apply (transport_weighted_volume_bound r s t hr hs ht _ _ _
    (transportY_even w r K u.1 x hx) (transportY_even w s K u.2 y hy)
    (transportY_even w t K (-u.1-u.2) z hz)).trans
  have h₁:=transportY_norm w r (by omega) K u.1 x hx hnx
  have h₂:=transportY_norm w s (by omega) K u.2 y hy hny
  have h₃:=transportY_norm w t (by omega) K (-u.1-u.2) z hz hnz
  calc
    _≤(1:ℝ)*1*1:=by gcongr
    _=1:=by norm_num

end YangEvenCuts
