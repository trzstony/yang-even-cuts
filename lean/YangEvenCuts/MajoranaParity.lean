import YangEvenCuts.MajoranaWords
import YangEvenCuts.EnvelopeTopPairing

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def fockParity (d:ℕ) : MajoranaOp d:=fockD (fun _=>-1)

theorem fockParity_star : star (fockParity d)=fockParity d:=fockD_star _

theorem fockParity_sq : fockParity d*fockParity d=1 := by
  unfold fockParity
  rw [fockD_mul]
  simp [fockD_one]

theorem fockParity_even (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) : fockParity d x=x := by
  ext S
  rw [fockParity,fockD_apply,fockWeight_const]
  by_cases h:Even S.card
  · rw [show ((-1:ℝ):ℂ)=-1 by norm_num,h.neg_one_pow,one_mul]
  · rw [hx _ h,mul_zero]

theorem fockParity_cre (i:Fin d) : fockParity d*Reused.cre i= -(Reused.cre i*fockParity d) := by
  unfold fockParity
  rw [fockD_cre]
  simp

theorem fockParity_ann (i:Fin d) : fockParity d*Reused.ann i= -(Reused.ann i*fockParity d) := by
  have h:=congrArg star (fockParity_cre i)
  rw [star_mul,star_neg,star_mul,fockParity_star,← Reused.star_ann,star_star] at h
  rw [h,neg_neg]

theorem fockParity_majorana (i:Fin (d+d)) :
    fockParity d*majorana d i= -(majorana d i*fockParity d) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [majorana_left,majoranaPlus,Reused.star_ann,mul_add,add_mul,fockParity_cre,fockParity_ann]
    abel
  · intro j
    rw [majorana_right,majoranaMinus,Reused.star_ann,mul_smul_comm,smul_mul_assoc,← smul_neg,
      mul_sub,sub_mul,fockParity_cre,fockParity_ann]
    congr 1
    abel

theorem fockParity_word (L:List (Fin (d+d))) :
    fockParity d*majoranaWord L=(-1:ℂ)^L.length • (majoranaWord L*fockParity d) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [majoranaWord_cons,← mul_assoc,fockParity_majorana,neg_mul,mul_assoc,ih,mul_smul_comm,← smul_neg]
    rw [List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,smul_neg]
    rw [show majorana d i*(majoranaWord L*fockParity d)=majorana d i*majoranaWord L*fockParity d by rw [mul_assoc]]

theorem fockParity_monomial (S:Finset (Fin (d+d))) :
    fockParity d*majoranaMonomial S=(-1:ℂ)^S.card • (majoranaMonomial S*fockParity d) := by
  unfold majoranaMonomial
  rw [fockParity_word,Finset.length_sort]

theorem majorana_odd_moment_zero (x:Reused.Fk (Fin d)) (hx:IsEvenFock x)
    (S:Finset (Fin (d+d))) (ho:Odd S.card) :
    ⟪x,majoranaMonomial S x⟫_ℂ=0 := by
  let Q:=fockParity d
  have hQ:star Q*Q=1:=by unfold Q; rw [fockParity_star,fockParity_sq]
  have hQx:Q x=x:=fockParity_even x hx
  have hanti:=fockParity_monomial S
  rw [ho.neg_one_pow,neg_one_smul] at hanti
  have he:Q (majoranaMonomial S x)=-(majoranaMonomial S x):=by
    have h:=congrArg (fun A:MajoranaOp d=>A x) hanti
    simpa [Q,mul_apply_eq_comp,LinearMap.neg_apply,PiLp.neg_apply,show fockParity d x=x from hQx] using h
  have hh:⟪Q x,Q (majoranaMonomial S x)⟫_ℂ=⟪x,majoranaMonomial S x⟫_ℂ:=by
    rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,← mul_apply_eq_comp,hQ,one_apply_eq_self]
  rw [hQx,he,inner_neg_right] at hh
  linear_combination hh / (-2:ℂ)

end
end YangEvenCuts
