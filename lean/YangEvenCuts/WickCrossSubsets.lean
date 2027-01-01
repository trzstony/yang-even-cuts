import YangEvenCuts.WickExteriorWord
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickSubsetTerm (s:ℂ) (b:ℝ) (F:WickBifunction d)
    (L:List (WickLabel d)) (I:Finset (WickLabel d)) (R:List (WickLabel d)) : WickOp d :=
  match L with
  | []=>F [] R
  | a::L=>if a∈I then
    (s*(-1:ℂ)^L.length) • wickListContract b a (fun Y=>wickSubsetTerm s b F L I Y) R
    else wickSubsetTerm s b (fun X Y=>F (a::X) Y) L I R

theorem wickSubsetTerm_congr (s:ℂ) (b:ℝ) (F:WickBifunction d) (L:List (WickLabel d))
    (I J:Finset (WickLabel d)) (R:List (WickLabel d)) (h:∀ a∈L,a∈I↔a∈J) :
    wickSubsetTerm s b F L I R=wickSubsetTerm s b F L J R := by
  induction L generalizing F R with
  | nil => rfl
  | cons a L ih =>
    rw [wickSubsetTerm,wickSubsetTerm]
    have ha:=h a (List.mem_cons_self)
    have ht:∀ t∈L,t∈I↔t∈J:=fun t ht=>h t (List.mem_cons_of_mem _ ht)
    by_cases hai:a∈I
    · rw [if_pos hai,if_pos (ha.mp hai)]
      congr 1
      exact congrArg (fun G=>wickListContract b a G R) (funext (fun Y=>ih F Y ht))
    · rw [if_neg hai,if_neg (fun hj=>hai (ha.mpr hj))]
      exact ih _ _ ht

theorem wickListContract_finset_sum {ι:Type*} (b:ℝ) (a:WickLabel d)
    (S:Finset ι) (F:ι→List (WickLabel d)→WickOp d) (R:List (WickLabel d)) :
    wickListContract b a (fun Y=>∑ i∈S,F i Y) R=
      ∑ i∈S,wickListContract b a (F i) R := by
  simp only [wickListContract,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem wickCrossScaled_powerset (s:ℂ) (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d))
    (hn:L.Nodup) :
    wickCrossScaled s b F L R=∑ I∈L.toFinset.powerset,wickSubsetTerm s b F L I R := by
  classical
  induction L generalizing F R with
  | nil => simp [wickCrossScaled,wickSubsetTerm]
  | cons a L ih =>
    have ha:a∉L:=(List.nodup_cons.mp hn).1
    have hl:L.Nodup:=(List.nodup_cons.mp hn).2
    have haf:a∉L.toFinset:=by simpa using ha
    rw [wickCrossScaled_cons,ih _ _ hl,List.toFinset_cons,Finset.sum_powerset_insert haf]
    have he:(fun Y=>wickCrossScaled s b F L Y)=fun Y=>∑ I∈L.toFinset.powerset,wickSubsetTerm s b F L I Y:=funext (fun Y=>ih F Y hl)
    rw [he,wickListContract_finset_sum,Finset.smul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro I hI
      have hsub:=Finset.mem_powerset.mp hI
      rw [wickSubsetTerm,if_neg (fun h=>haf (hsub h))]
    · apply Finset.sum_congr rfl
      intro I hI
      rw [wickSubsetTerm,if_pos (Finset.mem_insert_self a I)]
      congr 1
      apply wickListContract_congr
      intro j
      apply wickSubsetTerm_congr
      intro t ht
      have hne:t≠a:=fun e=>ha (e ▸ ht)
      simp [Finset.mem_insert,hne]

end
end YangEvenCuts
