import YangEvenCuts.WickPrecedingAdmissible

namespace YangEvenCuts
open scoped BigOperators
section
variable {d J L:ℕ}

noncomputable def wickSwapDataLeft (v u:WickPrecedingData d J L)
    (x:WickLossIndex d v.degree u.degree) : WickPrecedingData d J L :=
  let I:=(wickLossIndex_pair x).1
  let K:=(wickLossIndex_pair x).2
  { degree:=v.degree-(I.card+K.card)
    degree_le:=by have :=v.degree_le; omega
    degree_global:=by have :=v.degree_global; omega
    raw:=wickUnitCoeff (wickDoubleLeftCoeff v.raw I K)
    norm_le:=wickUnitCoeff_norm _ }

noncomputable def wickSwapDataRight (v u:WickPrecedingData d J L)
    (x:WickLossIndex d v.degree u.degree) : WickPrecedingData d J L :=
  let I:=(wickLossIndex_pair x).1
  let K:=(wickLossIndex_pair x).2
  { degree:=u.degree-(I.card+K.card)
    degree_le:=by have :=u.degree_le; omega
    degree_global:=by have :=u.degree_global; omega
    raw:=wickUnitCoeff (wickDoubleRightCoeff u.raw I K)
    norm_le:=wickUnitCoeff_norm _ }

abbrev WickDataSwapIndex (v u:WickPrecedingData d J L) :=
  WickLossIndex d v.degree u.degree ⊕ WickLossIndex d u.degree v.degree

noncomputable def wickDataSwapPair (v u:WickPrecedingData d J L) :
    WickDataSwapIndex v u → WickPrecedingData d J L × WickPrecedingData d J L :=
  Sum.elim (fun x=>(wickSwapDataLeft v u x,wickSwapDataRight v u x))
    (fun x=>(wickSwapDataLeft u v x,wickSwapDataRight u v x))

theorem wickDataSwapPair_word (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (v u:WickPrecedingData d J L) (x:WickDataSwapIndex v u) :
    wickCommWord B hB hJ v.degree_global u.degree_global v.raw u.raw x=
      [wickPrecedingData_letter B hB hJ (wickDataSwapPair v u x).1,
       wickPrecedingData_letter B hB hJ (wickDataSwapPair v u x).2] := by
  cases x <;> rfl

theorem wickPrecedingData_commutator (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (v u:WickPrecedingData d J L) (he:Even v.degree) :
    wickPrecedingData_op b B hB hJ v*wickPrecedingData_op b B hB hJ u-
      wickPrecedingData_op b B hB hJ u*wickPrecedingData_op b B hB hJ v=
      ∑ x:WickDataSwapIndex v u,wickCommWeight b B J v.raw u.raw x •
        (wickPrecedingData_op b B hB hJ (wickDataSwapPair v u x).1*
         wickPrecedingData_op b B hB hJ (wickDataSwapPair v u x).2) := by
  unfold wickPrecedingData_op wickPrecedingData_letter
  rw [wickPreceding_swap_expansion b B hB hJ v.degree_global u.degree_global he v.raw u.raw v.norm_le u.norm_le]
  apply Finset.sum_congr rfl
  intro x _
  rw [wickDataSwapPair_word]
  simp [wickBoundedWord,wickPrecedingData_letter]

theorem wickPrecedingData_commutator_both {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (v u:WickPrecedingData d (wickJ q) L) (he:Even v.degree∨Even u.degree) :
    ∃ (η:Type) (_:Fintype η) (c:η→ℂ) (p:η→WickPrecedingData d (wickJ q) L × WickPrecedingData d (wickJ q) L),
      (wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1 v*
        wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1 u-
       wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1 u*
        wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1 v=
       ∑ i,c i • (wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1 (p i).1*
        wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1 (p i).2)) ∧
       (∑ i,‖c i‖)≤(q:ℝ)^(-(2/5:ℝ)) := by
  classical
  rcases he with he|he
  · refine ⟨WickDataSwapIndex v u,inferInstance,wickCommWeight b B (wickJ q) v.raw u.raw,wickDataSwapPair v u,?_,?_⟩
    · exact wickPrecedingData_commutator b B hB _ v u he
    · exact wickCommWeight_bound hq hlarge b B hBq hb hb' v.degree_global u.degree_global he v.raw u.raw v.norm_le u.norm_le
  · refine ⟨WickDataSwapIndex u v,inferInstance,(fun x=> -wickCommWeight b B (wickJ q) u.raw v.raw x),wickDataSwapPair u v,?_,?_⟩
    · have hh:=wickPrecedingData_commutator b B hB (wickStableNumeric hq hlarge).1 u v he
      rw [←neg_sub,hh,←Finset.sum_neg_distrib]
      simp [neg_smul]
    · simp only [norm_neg]
      exact wickCommWeight_bound hq hlarge b B hBq hb hb' u.degree_global v.degree_global he u.raw v.raw u.norm_le v.norm_le

end
end YangEvenCuts
