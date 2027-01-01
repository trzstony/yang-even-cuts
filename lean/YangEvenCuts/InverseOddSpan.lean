import YangEvenCuts.InverseOperatorGroup
import YangEvenCuts.InverseRotationCre
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

noncomputable def inverseOddSpan (d:ℕ):Submodule ℂ (MajoranaOp d):=
  Submodule.span ℂ (Set.range (majorana d))

theorem inverseOdd_majorana (i:Fin (d+d)):majorana d i∈inverseOddSpan d:=
  Submodule.subset_span ⟨i,rfl⟩

theorem inverseOdd_ann (i:Fin d):Reused.ann i∈inverseOddSpan d:=by
  have h:Reused.ann i=(1/2:ℂ) • (majorana d (Fin.castAdd d i)+Complex.I • majorana d (Fin.natAdd d i)):=by
    rw [majorana_left,majorana_right,majoranaPlus,majoranaMinus,Reused.star_ann,smul_smul,Complex.I_mul_I,neg_one_smul]
    module
  rw [h]
  exact (inverseOddSpan d).smul_mem _ ((inverseOddSpan d).add_mem (inverseOdd_majorana _) ((inverseOddSpan d).smul_mem _ (inverseOdd_majorana _)))

theorem inverseOdd_cre (i:Fin d):Reused.cre i∈inverseOddSpan d:=by
  rw [inverseCre_majoranas]
  exact (inverseOddSpan d).smul_mem _ ((inverseOddSpan d).sub_mem (inverseOdd_majorana _) ((inverseOddSpan d).smul_mem _ (inverseOdd_majorana _)))

theorem inverseOdd_plus (i:Fin d):majoranaPlus Reused.ann i∈inverseOddSpan d:=by rw [←majorana_left]; exact inverseOdd_majorana _
theorem inverseOdd_minus (i:Fin d):majoranaMinus Reused.ann i∈inverseOddSpan d:=by rw [←majorana_right]; exact inverseOdd_majorana _

theorem inverseOdd_star (A:MajoranaOp d) (hA:A∈inverseOddSpan d):star A∈inverseOddSpan d:=by
  induction hA using Submodule.span_induction with
  | mem x hx=>obtain ⟨i,rfl⟩:=hx; rw [majorana_star]; exact inverseOdd_majorana i
  | zero=>rw [star_zero]; exact (inverseOddSpan d).zero_mem
  | add x y hx hy ihx ihy=>rw [star_add]; exact (inverseOddSpan d).add_mem ihx ihy
  | smul c x hx ih=>rw [star_smul]; exact (inverseOddSpan d).smul_mem _ ih

theorem inverseOdd_anti_scalar (A B:MajoranaOp d) (hA:A∈inverseOddSpan d) (hB:B∈inverseOddSpan d):
    ∃ c:ℂ,A*B+B*A=c • (1:MajoranaOp d):=by
  induction hA using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨i,rfl⟩:=hx
    induction hB using Submodule.span_induction with
    | mem y hy=>
      obtain ⟨j,rfl⟩:=hy
      by_cases h:i=j
      · subst j
        exact ⟨2,by rw [majorana_sq,two_smul]⟩
      · exact ⟨0,by rw [majorana_anti i j h,neg_add_cancel,zero_smul]⟩
    | zero=>exact ⟨0,by simp⟩
    | add x y hx hy ihx ihy=>
      obtain ⟨c,hc⟩:=ihx
      obtain ⟨e,he⟩:=ihy
      exact ⟨c+e,by rw [mul_add,add_mul,show majorana d i*x+majorana d i*y+(x*majorana d i+y*majorana d i)=
          (majorana d i*x+x*majorana d i)+(majorana d i*y+y*majorana d i) by abel,hc,he,add_smul]⟩
    | smul c x hx ih=>
      obtain ⟨a,ha⟩:=ih
      exact ⟨c*a,by rw [mul_smul_comm,smul_mul_assoc,←smul_add,ha,smul_smul]⟩
  | zero=>exact ⟨0,by simp⟩
  | add x y hx hy ihx ihy=>
    obtain ⟨c,hc⟩:=ihx
    obtain ⟨e,he⟩:=ihy
    exact ⟨c+e,by rw [mul_add,add_mul,show x*B+y*B+(B*x+B*y)=(x*B+B*x)+(y*B+B*y) by abel,hc,he,add_smul]⟩
  | smul c x hx ih=>
    obtain ⟨a,ha⟩:=ih
    exact ⟨c*a,by rw [mul_smul_comm,smul_mul_assoc,←smul_add,ha,smul_smul]⟩

theorem inverseOdd_toggle_conj (i:Fin d) (A:MajoranaOp d) (hA:A∈inverseOddSpan d):
    majoranaPlus Reused.ann i*A*star (majoranaPlus Reused.ann i)∈inverseOddSpan d:=by
  let T:=majoranaPlus Reused.ann i
  have hT:T∈inverseOddSpan d:=inverseOdd_plus i
  obtain ⟨c,hc⟩:=inverseOdd_anti_scalar T A hT hA
  have hs:T*T=1:=majoranaPlus_sq _ Reused.car_ann i
  have he:T*A*T=c • T-A:=by
    calc
      _=(T*A+A*T)*T-A*(T*T):=by noncomm_ring
      _=_:=by rw [hc,hs,smul_mul_assoc,one_mul,mul_one]
  change T*A*star T∈inverseOddSpan d
  rw [show star T=T from majoranaPlus_star _ i,he]
  exact (inverseOddSpan d).sub_mem ((inverseOddSpan d).smul_mem _ hT) hA

end YangEvenCuts
