import YangEvenCuts.WickContractionAppend

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

abbrev WickBifunction (d:ℕ) := List (WickLabel d)→List (WickLabel d)→WickOp d

/-- Cross-match expansion, retaining two residual words. The first
left label is either retained, or paired with a right label. Moving
that pair across the rest of the left word costs (-1)^|L|;
wickListContract accounts for its position in the right word. -/
noncomputable def wickCross (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) : WickOp d :=
  match L with
  | []=>F [] R
  | a::L'=>wickCross b (fun X Y=>F (a::X) Y) L' R+
      (-1:ℂ)^L'.length • wickListContract b a (fun Y=>wickCross b F L' Y) R

theorem wickCross_nil (b:ℝ) (F:WickBifunction d) (R:List (WickLabel d)) :
    wickCross b F [] R=F [] R:=rfl

theorem wickCross_cons (b:ℝ) (F:WickBifunction d) (a:WickLabel d) (L R:List (WickLabel d)) :
    wickCross b F (a::L) R=wickCross b (fun X Y=>F (a::X) Y) L R+
      (-1:ℂ)^L.length • wickListContract b a (fun Y=>wickCross b F L Y) R:=rfl

theorem wickCross_empty_right (b:ℝ) (F:WickBifunction d) (L:List (WickLabel d)) :
    wickCross b F L []=F L [] := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih => rw [wickCross_cons,wickListContract_nil,smul_zero,add_zero,ih]

theorem wickCross_add (b:ℝ) (F G:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>F X Y+G X Y) L R=wickCross b F L R+wickCross b G L R := by
  induction L generalizing F G R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCross_cons,wickCross_cons,wickCross_cons,ih]
    have he:(fun Y=>wickCross b (fun X Y=>F X Y+G X Y) L Y)=fun Y=>wickCross b F L Y+wickCross b G L Y:=funext (ih F G)
    rw [he,wickListContract_add,smul_add]
    abel

theorem wickCross_sub (b:ℝ) (F G:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>F X Y-G X Y) L R=wickCross b F L R-wickCross b G L R := by
  induction L generalizing F G R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCross_cons,wickCross_cons,wickCross_cons,ih]
    have he:(fun Y=>wickCross b (fun X Y=>F X Y-G X Y) L Y)=fun Y=>wickCross b F L Y-wickCross b G L Y:=funext (ih F G)
    rw [he,wickListContract_sub,smul_sub]
    abel

theorem wickCross_smul (b:ℝ) (s:ℂ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>s • F X Y) L R=s • wickCross b F L R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCross_cons,wickCross_cons,ih]
    have he:(fun Y=>wickCross b (fun X Y=>s • F X Y) L Y)=fun Y=>s • wickCross b F L Y:=funext (ih F)
    rw [he,wickListContract_smul,smul_add,smul_smul,smul_smul,mul_comm ((-1:ℂ)^L.length)]

theorem wickCross_mul_left (b:ℝ) (A:WickOp d) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>A*F X Y) L R=A*wickCross b F L R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCross_cons,wickCross_cons,ih]
    have he:(fun Y=>wickCross b (fun X Y=>A*F X Y) L Y)=fun Y=>A*wickCross b F L Y:=funext (ih F)
    rw [he,wickListContract_mul_left,mul_add,mul_smul_comm]

theorem wickCross_neg (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>-F X Y) L R= -wickCross b F L R := by
  simpa only [neg_one_smul] using wickCross_smul b (-1) F L R

end
end YangEvenCuts
