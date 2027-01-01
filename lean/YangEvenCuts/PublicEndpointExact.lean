import YangEvenCuts.SharpYangPhysicalSupport
import YangEvenCuts.EnvelopeMaximum
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace ComplexOrder Matrix
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem physicalCut_trace_exact {d k l:ℕ}
    (ρ:Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) (hp:ρ.PosSemidef) (ht:ρ.trace=1):
    (physicalCut ρ:Matrix (TensorIndex d k) (TensorIndex d k) ℂ).trace=((k+l).choose k:ℂ):=by
  obtain ⟨hP,hT⟩:=physicalCut_positive_trace (k:=k) (l:=l) ρ hp ht
  apply Complex.ext
  · simpa using hT
  · rw [Matrix.trace,Complex.im_sum,Complex.natCast_im]
    apply Finset.sum_eq_zero
    intro i _
    have hH:=hP.isHermitian
    have H:(star (physicalCut ρ i i):ℂ)=physicalCut ρ i i:=congrFun (congrFun hH.eq i) i
    have HH:=congrArg Complex.im H
    rw [Complex.star_def,Complex.conj_im] at HH
    change (physicalCut ρ i i).im=0
    linarith


end YangEvenCuts
