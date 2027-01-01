import YangEvenCuts.WickFamilyWordPointwise
import YangEvenCuts.WickGaussianPointwise

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {n a:ℕ}

theorem wickPhysical_symmetric_moment (b B α S μ:ℝ) (w₀:Form (2*n) 2) {q j:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (ha:a≤2*wickJ q)
    (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,
      WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y →
      ∀ u:Form (2*n+2*n) a,‖wickFock b (gradeEmbed u) y‖≤wickT B (wickJ q) a*‖gradeEmbed u‖)
    {s:ℕ} (hs:s≤3*wickM q) (hs0:0<s)
    (g:ι→ℝ) (lam:ℝ) (hlam:0≤lam) (hg:∀ i,0≤g i)
    (hsum:∑ i,g i=1) (hgLam:∀ i,g i≤lam) :
    let A:=fun i=>wickFock b (gradeEmbed (wickPrecedingLetter B hB (wickStableNumeric hq hlarge).1 ha (v i) (wickOrthonormal_member_norm v hv i)).coeff)
    (∑ f:Fin s→ι,wickSampleWeight g f*‖wickSymmetricVector (wickSampleWord A ξ) f‖^2)≤
      (Real.exp 1*(lam+1/(s:ℝ)))^s := by
  dsimp only
  let A:=fun i=>wickFock b (gradeEmbed (wickPrecedingLetter B hB (wickStableNumeric hq hlarge).1 ha (v i) (wickOrthonormal_member_norm v hv i)).coeff)
  have hw:∀ z:ι→ℂ,(∑ i,‖z i‖^2)=1→‖((∑ i,z i • A i)^s) ξ‖≤1:=
    fun z hz=>wickPhysical_combined_power_bound b B α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr hB ha ξ hξ v hv hprev hs z hz
  exact wickFamily_symmetric_bound g lam hlam hg hsum hgLam hs0 (wickSampleWord A ξ)
    (wickGaussian_pointwise_bound g hg A ξ hs0 hw)

end
end YangEvenCuts
