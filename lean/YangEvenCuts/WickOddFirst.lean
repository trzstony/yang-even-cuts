import YangEvenCuts.WickDoubleFormula
import YangEvenCuts.WickSharpDerivative

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wedgeFock_grade_comm (a c:ℕ) (v:Form (d+d) a) (u:Form (d+d) c) :
    wedgeFock (gradeEmbed u) (gradeEmbed v)=(-1:ℂ)^(a*c) • wedgeFock (gradeEmbed v) (gradeEmbed u) := by
  rw [wedgeFock_grade,wedgeFock_grade,←gradeEmbed_regrade (Nat.add_comm c a),wedge_comm_regrade,gradeEmbed_smul]

theorem wickOdd_wedge_cancel {a:ℕ} (v u:Form (d+d) a) (ha:Odd a) (b:ℝ) :
    wickFock b (wedgeFock (gradeEmbed v) (gradeEmbed u))+
    wickFock b (wedgeFock (gradeEmbed u) (gradeEmbed v))=0 := by
  rw [wedgeFock_grade_comm a a v u,map_smul]
  obtain ⟨k,hk⟩:=ha
  rw [show a*a=2*(2*k*k+2*k)+1 by nlinarith [hk],pow_succ,pow_mul]
  norm_num

theorem wickD_partner_sum (b:ℝ) (t:WickLabel d) :
    wickD b t (wickPartner d t)+wickD b (wickPartner d t) t=1 := by
  refine Fin.addCases ?_ ?_ t <;> intro i
  · rw [wickPartner_left,wickD_LR,wickD_RL,if_pos rfl,if_pos rfl]
    ring
  · rw [wickPartner_right,wickD_RL,wickD_LR,if_pos rfl,if_pos rfl]
    ring

theorem wickClosedWeight_singleton_odd (b:ℝ) (a:ℕ) (ha:Odd a) (t:WickLabel d) :
    wickClosedWeight 1 b a {t}=wickD b t (wickPartner d t) := by
  obtain ⟨k,hk⟩:=ha
  simp [wickClosedWeight,wickDeleteWeight,show a-1=2*k by omega,pow_mul]

theorem wickForwardTerm_singleton_odd (b:ℝ) {a:ℕ} (v:Form (d+d) a) (ha:Odd a)
    (u:Reused.Fk (WickLabel d)) (t:WickLabel d) :
    wickForwardTerm b v u {t}=
      wickD b t (wickPartner d t) •
        wickFock b (wedgeFock (Reused.ann t (gradeEmbed v)) (Reused.ann (wickPartner d t) u)) := by
  rw [wickForwardTerm,wickClosedWeight_singleton_odd b a ha]
  simp [wickOrderedAnn]

theorem wickAnn_grade_pred {a:ℕ} (v:Form (d+d) a) (ha:0<a) (t:WickLabel d) :
    ∃ w:Form (d+d) (a-1),Reused.ann t (gradeEmbed v)=gradeEmbed w := by
  let v':Form (d+d) (1+(a-1)):=regrade (by omega) v
  have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
  let I:DetIndex (d+d) 1:=⟨{t},by simp⟩
  refine ⟨partialContract v' I,?_⟩
  have h:=wickOrderedAnn_partialContract I v'
  rw [hv] at h
  simpa [I,wickOrderedAnn] using h

theorem wickAnn_even {a:ℕ} (v:Form (d+d) a) (ha:Odd a) (t:WickLabel d) :
    IsEvenFock (Reused.ann t (gradeEmbed v)) := by
  obtain ⟨k,hk⟩:=ha
  obtain ⟨w,hw⟩:=wickAnn_grade_pred v (by omega) t
  rw [hw]
  exact gradeEmbed_even w ⟨k,by omega⟩

set_option maxHeartbeats 1000000 in
/-- One-pair part of the odd anticommutator, combining the two directed
covariances without changing the order of the partners. -/
theorem wickOdd_one_pair (b:ℝ) {a:ℕ} (v w:Form (d+d) a) (ha:Odd a)
    (hw:gradeEmbed w=wickSharp (gradeEmbed v)) :
    (∑ t:WickLabel d,wickForwardTerm b w (gradeEmbed v) {t})+
    (∑ t:WickLabel d,wickForwardTerm b v (gradeEmbed w) {t})=
      ∑ t:WickLabel d,wickFock b (wedgeFock
        (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v))) := by
  classical
  have hswap : (∑ t:WickLabel d,wickForwardTerm b w (gradeEmbed v) {t}) =
      ∑ t:WickLabel d,wickForwardTerm b w (gradeEmbed v) {wickPartner d t} := by
    exact Fintype.sum_equiv (wickPartnerEquiv d).symm _ _ (fun t=>by
      change _=wickForwardTerm b w (gradeEmbed v) {wickPartner d (wickPartner d t)}
      rw [wickPartner_involutive])
  rw [hswap,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [wickForwardTerm_singleton_odd b w ha,wickForwardTerm_singleton_odd b v ha,
    wickPartner_involutive,hw,wickSharp_ann_odd t v ha,
    wedgeFock_even_comm_all _ _ (wickAnn_even v ha t),←add_smul,add_comm,wickD_partner_sum,one_smul]

end
end YangEvenCuts
