import YangEvenCuts.V3PositiveFamilyPhysical
import YangEvenCuts.WickPositiveFamilyScale

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {n a L:ℕ}
set_option maxHeartbeats 1000000
theorem v3Physical_positive_family_scaled (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (ha:a≤L) (haJ:a≤2*wickJ p) (he:Even a)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ k≤L,∀ w:Form (2*n+2*n) k,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) k*‖gradeEmbed w‖)
    (g:ι→ℝ) (lam:ℝ) (hl:0≤lam) (hg:∀ i,0≤g i) (hgLam:∀ i,g i≤lam) :
    (∑ i,g i*‖wickFock b (gradeEmbed (v i)) ξ‖^2)≤
      8*Real.exp 1*(lam+(∑ i,g i)/(wickM p:ℝ))*(wickT B (wickJ p) a)^2 := by
  let t:=∑ i,g i
  have ht:0≤t:=Finset.sum_nonneg (fun i _=>hg i)
  by_cases hzero:t=0
  · have hz:∀ i,g i=0:=by
      intro i
      have hh:=Finset.single_le_sum (f:=g) (fun i _=>hg i) (Finset.mem_univ i)
      change g i≤t at hh
      linarith [hg i]
    simp_rw [hz,zero_mul,Finset.sum_const_zero,zero_div,add_zero]
    positivity
  · have htpos:0<t:=lt_of_le_of_ne ht (Ne.symm hzero)
    let g':=fun i=>g i/t
    have hg':∀ i,0≤g' i:=fun i=>div_nonneg (hg i) ht
    have hg's:∑ i,g' i=1:=by
      unfold g'
      rw [←Finset.sum_div]
      change t/t=1
      exact div_self hzero
    have hg'l:∀ i,g' i≤lam/t:=fun i=>div_le_div_of_nonneg_right (hgLam i) ht
    have h:=v3Physical_positive_family b B α S μ w₀ hp hpq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq ha haJ he ξ hξ v hv hprev g' (lam/t) (div_nonneg hl ht) hg' hg's hg'l
    have h' :=mul_le_mul_of_nonneg_left h ht
    have hleft:t*(∑ i,g' i*‖wickFock b (gradeEmbed (v i)) ξ‖^2)=∑ i,g i*‖wickFock b (gradeEmbed (v i)) ξ‖^2:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold g'
      field_simp
    rw [hleft] at h'
    have he:t*(8*Real.exp 1*(lam/t+1/(wickM p:ℝ))*(wickT B (wickJ p) a)^2)=
      8*Real.exp 1*(lam+t/(wickM p:ℝ))*(wickT B (wickJ p) a)^2:=by
      have hm:0<(wickM p:ℝ):=by exact_mod_cast (show 0<wickM p by have hh:32≤wickM p:=(wickMarked_m_range hp hlarge).1; omega)
      field_simp
    rw [he] at h'
    exact h'


end
end YangEvenCuts
