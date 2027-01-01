import YangEvenCuts.WickEvenClosure

namespace YangEvenCuts
open scoped BigOperators
section
variable {n q:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem wickLarge_q_base {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) :
    (2:ℝ)^100≤q := by
  have hq0:0<(q:ℝ):=by positivity
  have hp: (2:ℝ)≤(q:ℝ)^(1/100:ℝ):=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega) : 1≤(q:ℝ)) (show (1/1000:ℝ)≤1/100 by norm_num)
    linarith
  have hh:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hp 100
  have he:((q:ℝ)^(1/100:ℝ))^(100:ℕ)=q:=by rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]; norm_num
  rw [he] at hh
  exact hh

theorem wickPhysical_full_induction (b B α S μ:ℝ) (w₀:Form (2*n) 2)
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hbd:b*((2*n):ℝ)=q) (hS:2*S=b*(1-b)*((2*n):ℝ))
    (hα:0<α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ)) (hBdef:B=2*S*wickTau q μ)
    (hS1:(q:ℝ)/4≤S) (hS2:S≤q/2) (hμ:0≤μ) (hμ2:μ≤2)
    (hD:4*(q:ℝ)^(1/14:ℝ)/α≤(q:ℝ)^(1/3:ℝ)/100) (hw:IsUnit w₀) :
    ∀ j:ℕ,1≤j→j≤wickJ q→∀ ξ:PlaneFock n,
    WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ→
    ∀ a≤2*j,∀ v:Form (2*n+2*n) a,‖wickFock b (gradeEmbed v) ξ‖≤wickT B (wickJ q) a*‖gradeEmbed v‖ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjJ ξ hξ a ha v
    have hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
    by_cases hj1:j=1
    · subst j
      have hcase:a=0∨a=1∨a=2:=by omega
      rcases hcase with rfl|rfl|rfl
      · rw [wickFock_zero_norm,wickT_zero,hξ.1,mul_one,one_mul]
      · exact wickBase_linear_T b B _ ξ hξ hJ v
      · rw [wickT_two,hBdef]
        exact wickBase_degree_two_tau q _ _ _ (wickLarge_q_base hq hlarge) b α S μ hα hS1 hS2 hμ hμ2 hD w₀ hw ξ hξ v
    · have hj2:2≤j:=by omega
      let k:=2*(j-1)
      have hk:2+k=2*j:=by unfold k; omega
      have hp:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
          ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) a*‖gradeEmbed w‖:=
        ih (j-1) (by omega) (by omega) (by omega)
      have hnest:=wickTestClass_nested (show j-1≤j by omega) _ ξ hξ
      have hlow:∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) a*‖gradeEmbed w‖:=hp ξ hnest
      have hodd (w:Form (2*n+2*n) (k+1)) :
          ‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) (k+1)*‖gradeEmbed w‖:=by
        apply wickOdd_induction hq hlarge b B hBq hb hb' (by omega) (⟨j-1,by unfold k; omega⟩ : Odd (k+1)) ξ w
        intro a ha u
        exact hlow a (by omega) u
      have hcur:∀ a<2+k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) a*‖gradeEmbed w‖:=by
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
        exact wickEven_induction_physical b B α S μ w₀ hq hlarge hj2 hjJ hb hb' hd hbd hS hα hα' hr hB hBq hBupper hBdef hk hS1 hS2 hμ hμ2 hD hw ξ hξ hp hcur v

end
end YangEvenCuts
