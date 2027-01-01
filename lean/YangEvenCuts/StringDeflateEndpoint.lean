import YangEvenCuts.StringDeflateUniform
import YangEvenCuts.StringDeflateSum
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000

theorem stringDeflate_endpoint (n p k t':ℕ) (hn:n=k+p+t'+2) (hn6:6≤n)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (htsum:∑ i,t i=1)
    (x:PlaneFock n) (hx:sectorGradeSupport (p+1) x) (hs:sectorSinglesDegree 1 x)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (t i))) p) (gradeEmbed u)) x=0)
    (hpk:0<p+k) (d:ℝ) (hd: d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) t))
    (hdsmall:d≤1/8) (hkδ:4*(k:ℝ)*d≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2)
    (hsmall:32*Real.exp 2*((p+k:ℕ):ℝ)^2*d^2≤ε):
    let α:=8*Real.exp 1*(k:ℝ)*d+68*Real.exp 2*(k:ℝ)^2*d^2
    ‖wedgeFock (subsetQ t k) x‖^2≤
      (1+α)*(((p:ℝ)+1)*((t':ℝ)+1)/(((k:ℝ)+p+1)*((k:ℝ)+t'+1)))*
      yang k (p+1) (t'+1)*((stringB (n-2) p k+ε)/(1-ε)^2)*‖x‖^2:=by
  dsimp only
  apply stringDeflate_mask_sum (fun i=>Real.sqrt (t i)) p k x hx hs htan t rfl
  · have hd0:0≤d:=by rw [hd]; exact Real.sqrt_nonneg _
    have H:(2:ℝ)≤((n-2:ℕ):ℝ):=by exact_mod_cast (show 2≤n-2 by omega)
    unfold stringB
    positivity [yang_pos k (p+1) (t'+1),show 0≤((n-2:ℕ):ℝ)-1 by linarith]
  · intro M hM hM2 hxs hts
    exact stringBlock_deflate_uniform n p k t' hn hn6 M hM hM2 t ht htsum (subsetSector M x) hxs hts hpk d hd hdsmall hkδ ε hε hε1 hsmall

end YangEvenCuts
