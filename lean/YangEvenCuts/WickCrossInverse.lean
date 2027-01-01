import YangEvenCuts.WickCrossScaled

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickCrossScaled_contract_right (s:ℂ) (b b':ℝ) (a:WickLabel d) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled s b (fun X Y=>(-1:ℂ)^X.length • wickListContract b' a (F X) Y) L R=
      (-1:ℂ)^L.length • wickListContract b' a (fun Y=>wickCrossScaled s b F L Y) R := by
  induction L generalizing F R with
  | nil => simp [wickCrossScaled_nil]
  | cons c L ih =>
    rw [wickCrossScaled_cons,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]
    have he:(fun X Y=>(-1:ℂ)^(c::X).length • wickListContract b' a (F (c::X)) Y)=
      fun X Y=> -((-1:ℂ)^X.length • wickListContract b' a (F (c::X)) Y):=by
        funext X Y
        rw [List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]
    rw [he,wickCrossScaled_neg,ih (fun X Y=>F (c::X) Y)]
    have h₁:(fun Y=>wickCrossScaled s b (fun X Y=>(-1:ℂ)^X.length • wickListContract b' a (F X) Y) L Y)=
      fun Y=>(-1:ℂ)^L.length • wickListContract b' a (fun Y=>wickCrossScaled s b F L Y) Y:=funext (ih F)
    rw [h₁,wickListContract_smul,smul_smul,mul_assoc,← mul_pow]
    norm_num
    have h₂:(fun Y=>wickCrossScaled s b F (c::L) Y)=fun Y=>wickCrossScaled s b (fun X Y=>F (c::X) Y) L Y+
        (s*(-1:ℂ)^L.length) • wickListContract b c (fun Y=>wickCrossScaled s b F L Y) Y:=funext (wickCrossScaled_cons s b F c L)
    rw [h₂,wickListContract_add,wickListContract_smul,smul_add,smul_smul,
      show (-1:ℂ)^L.length*(s*(-1:ℂ)^L.length)=s by rw [← mul_assoc,mul_comm ((-1:ℂ)^L.length) s,mul_assoc,← mul_pow]; norm_num,
      wickListContract_anticommute_mixed b b' c a]
    simp [smul_neg]
    abel

/-- Cross matchings compose by adding their pair parameters. Each pair
can be chosen at either expansion stage. -/
theorem wickCrossScaled_add_parameter (s t:ℂ) (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCrossScaled s b (wickCrossScaled t b F) L R=wickCrossScaled (s+t) b F L R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih =>
    rw [wickCrossScaled_cons (s+t),wickCrossScaled_cons s]
    have he:(fun X Y=>wickCrossScaled t b F (a::X) Y)=fun X Y=>
      wickCrossScaled t b (fun X' Y=>F (a::X') Y) X Y+
       t • ((-1:ℂ)^X.length • wickListContract b a (fun Y'=>wickCrossScaled t b F X Y') Y):=by
      funext X Y
      rw [wickCrossScaled_cons,smul_smul]
    rw [he,wickCrossScaled_add,wickCrossScaled_smul,ih (fun X Y=>F (a::X) Y),wickCrossScaled_contract_right]
    have h:=funext (ih F)
    rw [h,add_mul,add_smul,smul_smul]
    abel

theorem wickWord_inverse_cross (b:ℝ) (L R:List (WickLabel d)) :
    wickWord b (L++R)=wickCrossScaled (-1) b (fun X Y=>wickWord b X*wickWord b Y) L R := by
  have he:(fun X Y:List (WickLabel d)=>wickWord b X*wickWord b Y)=wickCrossScaled 1 b (fun X Y=>wickWord b (X++Y)):=by
    funext X Y
    rw [wickWord_cross_product,wickCrossScaled_one]
  rw [he,wickCrossScaled_add_parameter]
  norm_num [wickCrossScaled_zero]

end
end YangEvenCuts
