import YangEvenCuts.WickCrossProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- A scalar on each cross-pair. At +1 it is the forward matching
sum; at -1 it is the candidate inverse sum. -/
noncomputable def wickCrossScaled (s:ℂ) (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) : WickOp d :=
  match L with
  | []=>F [] R
  | a::L'=>wickCrossScaled s b (fun X Y=>F (a::X) Y) L' R+
      (s*(-1:ℂ)^L'.length) • wickListContract b a (fun Y=>wickCrossScaled s b F L' Y) R

theorem wickCrossScaled_nil (s:ℂ) (b:ℝ) (F:WickBifunction d) (R:List (WickLabel d)) :
    wickCrossScaled s b F [] R=F [] R:=rfl

theorem wickCrossScaled_cons (s:ℂ) (b:ℝ) (F:WickBifunction d) (a:WickLabel d) (L R:List (WickLabel d)) :
    wickCrossScaled s b F (a::L) R=wickCrossScaled s b (fun X Y=>F (a::X) Y) L R+
      (s*(-1:ℂ)^L.length) • wickListContract b a (fun Y=>wickCrossScaled s b F L Y) R:=rfl

theorem wickCrossScaled_zero (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled 0 b F L R=F L R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih => rw [wickCrossScaled_cons,zero_mul,zero_smul,add_zero,ih]

theorem wickCrossScaled_one (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled 1 b F L R=wickCross b F L R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCrossScaled_cons,wickCross_cons,one_mul,ih]
    congr 1
    congr 1
    exact congrArg (fun G=>wickListContract b a G R) (funext (ih F))

theorem wickCrossScaled_add (s:ℂ) (b:ℝ) (F G:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled s b (fun X Y=>F X Y+G X Y) L R=wickCrossScaled s b F L R+wickCrossScaled s b G L R := by
  induction L generalizing F G R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCrossScaled_cons,wickCrossScaled_cons,wickCrossScaled_cons,ih]
    have he:(fun Y=>wickCrossScaled s b (fun X Y=>F X Y+G X Y) L Y)=fun Y=>wickCrossScaled s b F L Y+wickCrossScaled s b G L Y:=funext (ih F G)
    rw [he,wickListContract_add,smul_add]
    abel

theorem wickCrossScaled_smul (s:ℂ) (b:ℝ) (r:ℂ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled s b (fun X Y=>r • F X Y) L R=r • wickCrossScaled s b F L R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCrossScaled_cons,wickCrossScaled_cons,ih]
    have he:(fun Y=>wickCrossScaled s b (fun X Y=>r • F X Y) L Y)=fun Y=>r • wickCrossScaled s b F L Y:=funext (ih F)
    rw [he,wickListContract_smul,smul_add,smul_smul,smul_smul,mul_comm (s*(-1:ℂ)^L.length)]

theorem wickCrossScaled_sub (s:ℂ) (b:ℝ) (F G:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled s b (fun X Y=>F X Y-G X Y) L R=wickCrossScaled s b F L R-wickCrossScaled s b G L R := by
  have he:(fun X Y=>F X Y-G X Y)=(fun X Y=>F X Y+(-1:ℂ) • G X Y):=by
    funext X Y
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he,wickCrossScaled_add,wickCrossScaled_smul,neg_one_smul,sub_eq_add_neg]

theorem wickCrossScaled_neg (s:ℂ) (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled s b (fun X Y=>-F X Y) L R= -wickCrossScaled s b F L R := by
  simpa only [neg_one_smul] using wickCrossScaled_smul s b (-1) F L R

end
end YangEvenCuts
