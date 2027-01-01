import YangEvenCuts.TransportSelection
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
variable {n:ℕ}

theorem transportY_support_degrees (w:Form (2*n) 2) (b:ℕ) (K u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x) (hW:3*K*Real.sqrt (particleR n b)≤(b:ℝ)/2)
    (S:Finset (Fin (2*n))) (hS:¬(b≤S.card ∧ S.card≤3*b)):
    transportY w b K u x S=0:=by
  classical
  unfold transportY
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro h hh
  have hwin:= (Finset.mem_filter.mp hh).2
  change |(h:ℝ)-(b:ℝ)|≤3*K*Real.sqrt (particleR n b) at hwin
  have ⟨hl,hu⟩:=abs_le.mp (hwin.trans hW)
  have hL:(b:ℝ)≤2*(h:ℝ):=by linarith
  have hU:2*(h:ℝ)≤3*(b:ℝ):=by linarith
  have hL':b≤2*h:=by exact_mod_cast hL
  have hU':2*h≤3*b:=by exact_mod_cast hU
  have hne:S.card≠2*h:=by intro he; exact hS ⟨by omega,by omega⟩
  have HH:=congrArg (fun z:PlaneFock n=>z S) (transportYComponent_grade w b h u x hx)
  rw [gradeProject_apply,if_neg hne] at HH
  exact HH.symm

theorem transportY_support_eventual :
    ∃ N:ℕ,1≤N ∧ ∀ (r n b:ℕ),N≤r → r≤b → b<n →
      ∀ (w:Form (2*n) 2) (u:ℝ) (x:PlaneFock n), gradeProject (2*n) (2*b) x=x →
        ∀ S:Finset (Fin (2*n)), ¬(b≤S.card ∧ S.card≤3*b) →
          transportY w b (transportK r) u x S=0:=by
  obtain ⟨N,hN,h⟩:=transport_drift_eventual (1/2) (by norm_num)
  refine ⟨N,hN,?_⟩
  intro r n b hr hrb hbn w u x hx S hS
  have HH:=h r n b hr hrb hbn
  have hK:0≤transportK r:=by unfold transportK; positivity
  exact transportY_support_degrees w b (transportK r) u x hx
    (by nlinarith only [HH,show 0≤transportK r*Real.sqrt (particleR n b) by positivity]) S hS
end YangEvenCuts
