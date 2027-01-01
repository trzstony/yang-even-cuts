import YangEvenCuts.WickPhaseClosed
import YangEvenCuts.WickCoefficientProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickOrderedAnn (A:List (WickLabel d)) : EndOp (Reused.Fk (WickLabel d)) :=
  match A with
  | []=>1
  | a::L=>wickOrderedAnn L*Reused.ann a

noncomputable def wickDeleteWeight (b:ℝ) (A:List (WickLabel d)) : ℂ :=
  (A.map (fun a=>wickD b a (wickPartner d a))).prod

theorem wickMultiDelete_linear (b:ℝ) (A:List (WickLabel d)) (T:Reused.Fk (WickLabel d)→ₗ[ℂ] WickOp d)
    (R:List (WickLabel d)) :
    wickMultiDelete b A (fun Y=>T (wickExteriorWord Y)) R=
      wickDeleteWeight b A • T (wickOrderedAnn (A.map (wickPartner d)) (wickExteriorWord R)) := by
  induction A generalizing T R with
  | nil => simp [wickMultiDelete,wickDeleteWeight,wickOrderedAnn]
  | cons a A ih =>
    rw [wickMultiDelete]
    have he:(wickMultiDelete b A (fun Y=>T (wickExteriorWord Y)))=
        fun Y=>wickDeleteWeight b A • T (wickOrderedAnn (A.map (wickPartner d)) (wickExteriorWord Y)):=funext (ih T)
    rw [he,wickListContract_smul]
    let J:=T.comp (wickOrderedAnn (A.map (wickPartner d)))
    have hh : wickListContract b a (fun Y=>T (wickOrderedAnn (A.map (wickPartner d)) (wickExteriorWord Y))) R=
        J (auxDelete b a R) := by
      rw [auxDelete_sum,map_sum,wickListContract]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    rw [hh,auxDelete_ann,map_smul,smul_smul]
    simp only [wickDeleteWeight,List.map_cons,List.prod_cons,wickOrderedAnn,mul_apply_eq_comp]
    change _ = (wickD b a (wickPartner d a) * wickDeleteWeight b A) • _
    rw [mul_comm]
    rfl

theorem wickDeleteWeight_finset (b:ℝ) (A:List (WickLabel d)) (h:A.Nodup) :
    wickDeleteWeight b A=∏ a∈A.toFinset,wickD b a (wickPartner d a) := by
  classical
  induction A with
  | nil => simp [wickDeleteWeight]
  | cons a A ih =>
    rw [wickDeleteWeight,List.map_cons,List.prod_cons,List.toFinset_cons,
      Finset.prod_insert (by simpa using (List.nodup_cons.mp h).1)]
    congr 1
    exact ih (List.nodup_cons.mp h).2

theorem wickOrderedAnn_cons_apply (a:WickLabel d) (A:List (WickLabel d)) (v:Reused.Fk (WickLabel d)) :
    wickOrderedAnn (a::A) v=wickOrderedAnn A (Reused.ann a v):=rfl

theorem wickOrderedAnn_linear (A:List (WickLabel d)) (v:Reused.Fk (WickLabel d)) :
    wickOrderedAnn A v=∑ S:Finset (WickLabel d),v S • wickOrderedAnn A (fockDelta S) := by
  conv_lhs => rw [←fockDelta_span v]
  simp [map_sum,map_smul]

end
end YangEvenCuts
