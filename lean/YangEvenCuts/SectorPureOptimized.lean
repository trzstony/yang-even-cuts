import YangEvenCuts.SectorPureScalar
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 650000
variable {n:ℕ}

theorem sector_pure_optimized (j k l:ℕ) (hj:0<j) (hkl:l≤j+k) (u v w:PlaneFock n)
    (hu:sectorPure j u) (hv:sectorPure k v) (hw:sectorPure l w):
    ‖sectorPureVolume u v w‖^2≤(2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j*(‖u‖^2*‖v‖^2*‖w‖^2):=by
  let a:ℝ:=(j:ℝ)/(2*((k:ℝ)+j))
  let b:ℝ:=(1-a)/2
  obtain ⟨ha,hb,hs,hscalar⟩:=sector_pure_scalar j k l hj hkl
  change 0<a at ha
  change 0<b at hb
  change a+b+b=1 at hs
  change ((1-a)/a)^j*((1-b)/b)^k*((1-b)/b)^l≤_ at hscalar
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have h:=sector_pure_single_bound a b b ha hb hb hs j k l u v w hu hv hw
  let D:=((1-a)/a)^j*((1-b)/b)^k*((1-b)/b)^l
  have hD:0<D:=by unfold D; positivity [show 0<1-a by linarith,show 0<1-b by linarith]
  have HH:=mul_le_mul_of_nonneg_right h hD.le
  have he:‖sectorPureVolume u v w‖^2*(a/(1-a))^j*(b/(1-b))^k*(b/(1-b))^l*D=‖sectorPureVolume u v w‖^2:=by
    unfold D
    rw [←inv_div a (1-a),←inv_div b (1-b),inv_pow,inv_pow,inv_pow]
    have ha0:(a/(1-a))^j≠0:=by positivity [show 0<1-a by linarith]
    have hb0:(b/(1-b))^k≠0:=by positivity [show 0<1-b by linarith]
    have hc0:(b/(1-b))^l≠0:=by positivity [show 0<1-b by linarith]
    field_simp
  rw [he] at HH
  exact HH.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hscalar (by positivity))

end YangEvenCuts
