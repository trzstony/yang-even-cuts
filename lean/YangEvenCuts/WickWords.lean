import YangEvenCuts.WickLabels

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

/-- Recursive partial-matching expansion. In the paired term the first
label is moved with its chosen partner to the front, contributing
(-1)^j from the j intervening labels and the scalar -D. -/
noncomputable def wickWord (b:ℝ) (L:List (WickLabel d)) : WickOp d :=
  match L with
  | []=>1
  | a::R=>wickLetter d a * wickWord b R -
      ∑ j:Fin R.length, ((-1:ℂ)^j.val*wickD b a (R.get j)) • wickWord b (R.eraseIdx j.val)
termination_by L.length
decreasing_by
  · simp_wf
  · simp_wf
    have h:=List.length_eraseIdx_le R j.val
    omega

theorem wickWord_nil (b:ℝ) : wickWord b ([]:List (WickLabel d))=1 := by rw [wickWord]

theorem wickWord_cons (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (a::L)=wickLetter d a*wickWord b L-
      ∑ j:Fin L.length, ((-1:ℂ)^j.val*wickD b a (L.get j)) • wickWord b (L.eraseIdx j.val) := by rw [wickWord]

theorem wickWord_single (b:ℝ) (a:WickLabel d) : wickWord b [a]=wickLetter d a := by
  rw [wickWord_cons,wickWord_nil]
  simp

theorem wickWord_pair (b:ℝ) (a c:WickLabel d) :
    wickWord b [a,c]=wickLetter d a*wickLetter d c-(wickD b a c) • 1 := by
  rw [wickWord_cons,wickWord_single]
  congr 1
  change (∑ j:Fin 1,((-1:ℂ)^j.val*wickD b a ([c].get j)) • wickWord b ([c].eraseIdx j.val))=_
  rw [Fin.sum_univ_one]
  simp [wickWord_nil]


theorem wickWord_pair_alternates (b:ℝ) (a c:WickLabel d) :
    wickWord b [a,c]= -wickWord b [c,a] := by
  rw [wickWord_pair,wickWord_pair]
  have h:=wickLetter_car b a c
  rw [add_smul] at h
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (wickLetter d a*wickLetter d c+wickLetter d c*wickLetter d a)-(wickD b a c • 1+wickD b c a • 1):=by abel
    _ = 0:=by rw [h,sub_self]

theorem wickWord_pair_same_zero (b:ℝ) (a:WickLabel d) :
    wickWord b [a,a]=0 := by
  have h:=wickWord_pair_alternates b a a
  have he:(2:ℂ) • wickWord b [a,a]=0:=by
    rw [two_smul]
    calc
      _ = -wickWord b [a,a]+wickWord b [a,a]:=congrArg (fun t=>t+wickWord b [a,a]) h
      _ = 0:=neg_add_cancel _
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem wickWord_pair_normal (b:ℝ) (i j:Fin d) :
    wickWord b [Fin.castAdd d i,Fin.natAdd d j]=
      Reused.cre i*Reused.ann j-(if i=j then (b:ℂ) else 0) • 1 := by
  rw [wickWord_pair,wickLetter_left,wickLetter_right,wickD_LR]

theorem wickWord_pair_star (b:ℝ) (a c:WickLabel d) :
    star (wickWord b [a,c])=wickWord b [wickPartner d c,wickPartner d a] := by
  rw [wickWord_pair,wickWord_pair,star_sub,star_mul,wickLetter_star,wickLetter_star,star_smul,star_one,wickD_star_partner]

/-- On a homogeneous coefficient array the chosen increasing word is
used; full alternation will make this independent of coordinates. -/
noncomputable def wickOnForm (b:ℝ) {a:ℕ} (v:Form (d+d) a) : WickOp d :=
  ∑ I:DetIndex (d+d) a,v I • wickWord b (I.val.sort (·≤·))

theorem wickOnForm_add (b:ℝ) {a:ℕ} (v w:Form (d+d) a) :
    wickOnForm b (v+w)=wickOnForm b v+wickOnForm b w := by
  unfold wickOnForm
  simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem wickOnForm_smul (b:ℝ) {a:ℕ} (c:ℂ) (v:Form (d+d) a) :
    wickOnForm b (c • v)=c • wickOnForm b v := by
  unfold wickOnForm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I _
  simp [Pi.smul_apply,smul_eq_mul,smul_smul]

end
end YangEvenCuts
