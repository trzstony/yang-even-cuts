import YangEvenCuts.V3StableClass
import YangEvenCuts.WickStableEndpoint

namespace YangEvenCuts
section
variable {n:ℕ}
theorem v3PhysicalClass_stability (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    {ι:Type*} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter (2*n) (wickJ p)))
    (hl:∀ i∈I,(us i).length≤3*wickM p) (hc:∑ i∈I,‖c i‖≤1)
    (hN:∀ i∈I,∀ u∈us i,V3Normalized B u)
    (hn:wickClassTheta p≤‖wickWordAverage b I c us ξ‖):
    V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀)
      (((‖wickWordAverage b I c us ξ‖:ℝ):ℂ)⁻¹ • wickWordAverage b I c us ξ) := by
  obtain ⟨hJ,hJp,hw,hs⟩:=wickStableNumeric hp hlarge
  exact v3TestClass_stable b B (by omega) hjJ _ ξ hξ I c us hl hc
    (by have :=hw (j-1); omega) _ (wickStableK_ge_one (by omega)) hN
    (fun Q hQ u x hu hx=>v3PhysicalTests_letter b B α S μ w₀ hp hpq hlarge hB hb hb' hd hα hα' hr Q hQ u hu x hx)
    (hs j (by omega) hjJ) hn

end
end YangEvenCuts
