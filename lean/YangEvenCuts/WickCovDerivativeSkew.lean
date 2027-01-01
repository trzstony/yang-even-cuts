import YangEvenCuts.WickCovDerivative
import YangEvenCuts.WickPhysicalLower

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickLetterLinear_car (b:ℝ) (v:WickLabel d→ℂ) (t:WickLabel d) :
    wickLetterLinear v*wickLetter d t+wickLetter d t*wickLetterLinear v=
      (∑ s,v s*(wickD b s t+wickD b t s)) • (1:WickOp d) := by
  simp only [wickLetterLinear,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,←Finset.sum_add_distrib,←smul_add,wickLetter_car b,smul_smul,Finset.sum_smul]

theorem wickDprime_skew (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t)) (a t:WickLabel d) :
    wickDprime b M a t+wickDprime b M t a=0 := by
  have hzero:wickComm B (wickLetter d a*wickLetter d t+wickLetter d t*wickLetter d a)=0:=by
    rw [wickLetter_car b,wickComm_smul,wickComm]
    simp
  rw [wickComm_add,wickComm_mul,wickComm_mul,hM,hM] at hzero
  have h₁:=wickLetterLinear_car b (fun s=>M s a) t
  have h₂:=wickLetterLinear_car b (fun s=>M s t) a
  have hs : (wickDprime b M a t+wickDprime b M t a) • (1:WickOp d)=0 := by
    calc
      _ = (wickLetterLinear (fun s=>M s a)*wickLetter d t+wickLetter d t*wickLetterLinear (fun s=>M s a))+
           (wickLetterLinear (fun s=>M s t)*wickLetter d a+wickLetter d a*wickLetterLinear (fun s=>M s t)) := by
        rw [h₁,h₂,←add_smul]
        congr 1
        simp only [wickDprime,mul_add,Finset.sum_add_distrib]
        abel
      _ = 0 := by rw [←hzero]; abel
  have hn:(1:WickOp d)≠0:=by
    intro h
    have hv:=congrArg (fun X:WickOp d=>X (fockDelta ∅)) h
    have he:=congrArg (fun v:Reused.Fk (Fin d)=>v ∅) hv
    norm_num [fockDelta_apply] at he
  exact (smul_eq_zero.mp hs).resolve_right hn

theorem wickDprime_diagonal (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t)) (a:WickLabel d) :
    wickDprime b M a a=0 := by
  have h:=wickDprime_skew b B M hM a a
  linear_combination h / 2

end
end YangEvenCuts
