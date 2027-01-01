import YangEvenCuts.V3EvenClosure
import YangEvenCuts.WickFullInduction

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n p q:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
theorem v3Physical_full_induction (b B α S μ:ℝ) (w₀:Form (2*n) 2)
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ))
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hbd:b*((2*n:ℕ):ℝ)=q) (hS:2*S=b*(1-b)*((2*n:ℕ):ℝ))
    (hα:0<α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ)) (hBdef:B=2*S*wickTau p μ)
    (hS1:(q:ℝ)/4≤S) (hS2:S≤q/2) (hμ:0≤μ) (hμ2:μ≤2)
    (hD:4*(p:ℝ)^(1/14:ℝ)/α≤v3BaseError p q/100) (hw:IsUnit w₀) :
    ∀ j:ℕ,1≤j→j≤wickJ p→∀ ξ:PlaneFock n,
    V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ→
    ∀ a≤2*j,∀ v:Form (2*n+2*n) a,‖wickFock b (gradeEmbed v) ξ‖≤wickT B (wickJ p) a*‖gradeEmbed v‖ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjJ ξ hξ a ha v
    have hJ:1≤wickJ p:=(wickStableNumeric hp hlarge).1
    by_cases hj1:j=1
    · subst j
      have hcase:a=0∨a=1∨a=2:=by omega
      rcases hcase with rfl|rfl|rfl
      · rw [wickFock_zero_norm,wickT_zero,hξ.1,mul_one,one_mul]
      · have hh:=wickFock_one_norm b v ξ
        rw [hξ.1,mul_one] at hh
        rw [wickT_one]
        have h:(1:ℝ)≤wickJ p:=by exact_mod_cast hJ
        exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
      · rw [wickT_two,hBdef]
        exact v3Base_degree_two_tau p q _ _ _ (wickLarge_q_base hp hlarge) (by omega) b α S μ hα hS1 hS2 hμ hμ2 hD w₀ hw ξ hξ v
    · have hj2:2≤j:=by omega
      let k:=2*(j-1)
      have hk:2+k=2*j:=by unfold k; omega
      have hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
          ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) a*‖gradeEmbed w‖:=
        ih (j-1) (by omega) (by omega) (by omega)
      have hnest:=v3TestClass_nested (show j-1≤j by omega) _ ξ hξ
      have hlow:∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) a*‖gradeEmbed w‖:=hprev ξ hnest
      have hodd (w:Form (2*n+2*n) (k+1)) :
          ‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) (k+1)*‖gradeEmbed w‖:=by
        apply wickOdd_induction hp hlarge b B (by
          have h:(p:ℝ)≤q:=by exact_mod_cast hpq
          linarith) hb hb' (by omega) (⟨j-1,by unfold k; omega⟩ : Odd (k+1)) ξ w
        intro a ha u
        exact hlow a (by omega) u
      have hcur:∀ a<2+k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) a*‖gradeEmbed w‖:=by
        intro a ha u
        by_cases h:a≤k
        · exact hlow a h u
        · have he:a=k+1:=by omega
          subst a
          exact hodd u
      by_cases h:a<2+k
      · exact hcur a h v
      · have he:a=2+k:=by omega
        subst a
        exact v3Even_induction_physical b B α S μ w₀ hp hpq hlarge hj2 hjJ hb hb' hd hbd hS hα hα' hr hB hBq hBupper hBdef hk hS1 hS2 hμ hμ2 hD hw ξ hξ hprev hcur v


end
end YangEvenCuts
