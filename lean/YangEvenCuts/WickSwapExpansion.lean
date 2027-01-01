import YangEvenCuts.WickLossSum
import YangEvenCuts.WickSwapNumeric

namespace YangEvenCuts
open scoped BigOperators
section
variable {d J a c:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickLossIndex_total {a c:ℕ} (x:WickLossIndex d a c) :
    (wickLossIndex_pair x).1.card+(wickLossIndex_pair x).2.card=x.1.val := by
  rcases x with ⟨h,l,I,K⟩
  have hl: l.val≤h.val:=(Finset.mem_Icc.mp l.property).2
  change I.val.card+K.val.card=h.val
  rw [I.property,K.property]
  omega

theorem wickLossIndex_bounds {a c:ℕ} (x:WickLossIndex d a c) :
    0<x.1.val ∧ x.1.val≤a ∧ x.1.val≤c := by
  have h:=Finset.mem_Icc.mp x.1.property
  omega

noncomputable def wickSwapWeight (b B:ℝ) (J:ℕ) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c) : ℂ :=
  let I:=(wickLossIndex_pair x).1
  let K:=(wickLossIndex_pair x).2
  (wickClosedWeight 1 b a I * wickClosedWeight (-1) b (a-I.card) K) *
    ((wickDrop B J a x.1.val*wickDrop B J c x.1.val*
      ‖wickLeftResidual K (wickLeftResidual I (gradeEmbed v))‖*
      ‖wickRightResidual K (wickRightResidual I (gradeEmbed u))‖:ℝ):ℂ)

noncomputable def wickSwapWord (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c) : List (WickBoundedLetter d J) :=
  let I:=(wickLossIndex_pair x).1
  let K:=(wickLossIndex_pair x).2
  [wickResidualLetter B hB hJ (by omega : a-(I.card+K.card)≤2*J) (wickDoubleLeftCoeff v I K),
   wickResidualLetter B hB hJ (by omega : c-(I.card+K.card)≤2*J) (wickDoubleRightCoeff u I K)]

theorem wickSwapWord_length (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c) : (wickSwapWord B hB hJ ha hc v u x).length=2:=rfl

theorem wickSwapWord_degrees (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c) :
    ∀ w∈wickSwapWord B hB hJ ha hc v u x,w.degree<a ∨ w.degree<c := by
  have h:=wickLossIndex_bounds x
  have ht:=wickLossIndex_total x
  intro w hw
  unfold wickSwapWord at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · left; rw [wickResidualLetter_degree]; omega
  · right; rw [wickResidualLetter_degree]; omega

set_option maxHeartbeats 800000 in
theorem wickSwapTerm_word (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c) :
    (((wickT B J a*wickT B J c:ℝ):ℂ)⁻¹) •
      wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u)
        (wickLossIndex_pair x).1 (wickLossIndex_pair x).2 =
    wickSwapWeight b B J v u x • wickBoundedWord b (wickSwapWord B hB hJ ha hc v u x) := by
  let I:=(wickLossIndex_pair x).1
  let K:=(wickLossIndex_pair x).2
  have hx:=wickLossIndex_bounds x
  have ht:I.card+K.card=x.1.val:=wickLossIndex_total x
  have hL:=wickDoubleLeft_grade v I K (by omega)
  have hR:=wickDoubleRight_grade u I K (by omega)
  have hJr:(1:ℝ)≤J:=by exact_mod_cast hJ
  have hB0:0<B:=by linarith
  have hTa:((wickT B J a:ℝ):ℂ)≠0:=by exact_mod_cast (wickT_pos hB0 hJ a).ne'
  have hTc:((wickT B J c:ℝ):ℂ)≠0:=by exact_mod_cast (wickT_pos hB0 hJ c).ne'
  unfold wickDoubleTerm
  change _ • (_ • (wickFock b (wickLeftResidual K (wickLeftResidual I (gradeEmbed v)))*
    wickFock b (wickRightResidual K (wickRightResidual I (gradeEmbed u)))))=_
  have ha':a-(I.card+K.card)≤2*J:=by omega
  have hc':c-(I.card+K.card)≤2*J:=by omega
  have hLop:=wickResidualLetter_apply b B hB hJ ha' (wickDoubleLeftCoeff v I K)
  have hRop:=wickResidualLetter_apply b B hB hJ hc' (wickDoubleRightCoeff u I K)
  rw [←hL,←hR,hLop,hRop]
  simp only [wickSwapWeight,wickSwapWord,wickBoundedWord,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]

  congr 1
  rw [Complex.ofReal_mul, mul_inv,wickDrop,wickDrop]
  simp only [←hL,←hR,ht,Complex.ofReal_mul,Complex.ofReal_div]
  field_simp
  rw [hL,hR]
  ring

end
end YangEvenCuts
