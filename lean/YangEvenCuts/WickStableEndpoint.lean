import YangEvenCuts.WickStablePhysical

namespace YangEvenCuts
attribute [local irreducible] expGram
section
variable {n:ℕ}

theorem wickStable_large_cutoff : ∃ Q:ℕ,∀ q:ℕ,Q≤q→2≤q ∧ 600002≤(q:ℝ)^(1/1000:ℝ) := by
  let z:ℝ:= (600002:ℝ)^(1000:ℝ)
  refine ⟨⌈z⌉₊+2,?_⟩
  intro q hq
  refine ⟨by omega,?_⟩
  have hq':⌈z⌉₊≤q:=(Nat.le_add_right _ _).trans hq
  have hh:z≤(q:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr hq')
  have he:z^(1/1000:ℝ)=(600002:ℝ):=by
    dsimp only [z]
    rw [←Real.rpow_mul (by norm_num)]
    have hn:(1000:ℝ)*(1/1000)=1:=by norm_num
    rw [hn,Real.rpow_one]
  rw [←he]
  exact Real.rpow_le_rpow (by dsimp [z]; positivity) hh (by norm_num)


theorem wickPhysicalClass_stability (b α S μ:ℝ) (w₀:Form (2*n) 2) {q j:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:Reused.Fk (Fin (2*n)))
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    {ι:Type*} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter (2*n) (wickJ q)))
    (hl:∀ i∈I,(us i).length≤3*wickM q) (hc:∑ i∈I,‖c i‖≤1)
    (hn:wickClassTheta q≤‖wickWordAverage b I c us ξ‖) :
    WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀)
      (((‖wickWordAverage b I c us ξ‖:ℝ):ℂ)⁻¹ • wickWordAverage b I c us ξ) := by
  obtain ⟨hJ,hJq,hw,hs⟩:=wickStableNumeric hq hlarge
  exact wickTestClass_stable (d:=2*n) b (by omega) hjJ _ ξ hξ I c us hl hc
    (by have :=hw (j-1); omega) _ (wickStableK_ge_one (by omega))
    (wickPhysicalTests_letter b α S μ w₀ hq hJ hJq hb hb' hd hα hα' hr)
    (hs j (by omega) hjJ) hn

end
end YangEvenCuts
