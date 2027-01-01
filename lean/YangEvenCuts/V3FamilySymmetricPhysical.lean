import YangEvenCuts.V3FamilyWordPointwise
import YangEvenCuts.WickFamilySymmetricPhysical

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {n a:ℕ}
set_option maxHeartbeats 1000000
theorem v3Physical_symmetric_moment (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (ha:a≤2*wickJ p)
    (ξ:PlaneFock n)
    (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,
      V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y →
      ∀ u:Form (2*n+2*n) a,‖wickFock b (gradeEmbed u) y‖≤wickT B (wickJ p) a*‖gradeEmbed u‖)
    {s:ℕ} (hs:s≤3*wickM p) (hs0:0<s)
    (g:ι→ℝ) (lam:ℝ) (hlam:0≤lam) (hg:∀ i,0≤g i)
    (hsum:∑ i,g i=1) (hgLam:∀ i,g i≤lam) :
    let A:=fun i=>wickFock b (gradeEmbed (wickPrecedingLetter B hB (wickStableNumeric hp hlarge).1 ha (v i) (wickOrthonormal_member_norm v hv i)).coeff)
    (∑ f:Fin s→ι,wickSampleWeight g f*‖wickSymmetricVector (wickSampleWord A ξ) f‖^2)≤
      (Real.exp 1*(lam+1/(s:ℝ)))^s := by
  dsimp only
  let A:=fun i=>wickFock b (gradeEmbed (wickPrecedingLetter B hB (wickStableNumeric hp hlarge).1 ha (v i) (wickOrthonormal_member_norm v hv i)).coeff)
  have hw:∀ z:ι→ℂ,(∑ i,‖z i‖^2)=1→‖((∑ i,z i • A i)^s) ξ‖≤1:=
    fun z hz=>v3Physical_combined_power_bound b B α S μ w₀ hp hpq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq ha ξ hξ v hv hprev hs z hz
  exact wickFamily_symmetric_bound g lam hlam hg hsum hgLam hs0 (wickSampleWord A ξ)
    (wickGaussian_pointwise_bound g hg A ξ hs0 hw)


end
end YangEvenCuts
