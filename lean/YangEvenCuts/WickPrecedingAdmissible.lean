import YangEvenCuts.WickSwapEndpoint

namespace YangEvenCuts
section
variable {d J L:ℕ}

/-- Unscaled homogeneous data for a preceding letter; the cutoff L can be
strictly below the global Wick degree bound 2J. -/
structure WickPrecedingData (d J L:ℕ) where
  degree : ℕ
  degree_le : degree≤L
  degree_global : degree≤2*J
  raw : Form (d+d) degree
  norm_le : ‖gradeEmbed raw‖≤1

noncomputable def wickPrecedingData_letter (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (v:WickPrecedingData d J L) : WickBoundedLetter d J :=
  wickPrecedingLetter B hB hJ v.degree_global v.raw v.norm_le

noncomputable def wickPrecedingData_op (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (v:WickPrecedingData d J L) : WickOp d :=
  wickFock b (gradeEmbed (wickPrecedingData_letter B hB hJ v).coeff)

noncomputable def wickPrecedingData_sharp (v:WickPrecedingData d J L) : WickPrecedingData d J L :=
  {degree:=v.degree,degree_le:=v.degree_le,degree_global:=v.degree_global,
   raw:=Classical.choose (wickSharp_grade v.raw),
   norm_le:=by rw [←Classical.choose_spec (wickSharp_grade v.raw),wickSharp_norm]; exact v.norm_le}

theorem wickPrecedingData_sharp_degree (v:WickPrecedingData d J L) :
    (wickPrecedingData_sharp v).degree=v.degree:=rfl

theorem wickPrecedingData_sharp_op (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (v:WickPrecedingData d J L) :
    wickPrecedingData_op b B hB hJ (wickPrecedingData_sharp v)=
      star (wickPrecedingData_op b B hB hJ v) := by
  unfold wickPrecedingData_op wickPrecedingData_letter
  rw [wickPrecedingLetter_apply,wickPrecedingLetter_apply,star_smul]
  have hraw:gradeEmbed (wickPrecedingData_sharp v).raw=wickSharp (gradeEmbed v.raw):=
    (Classical.choose_spec (wickSharp_grade v.raw)).symm
  rw [hraw,wickSharp_map,wickPrecedingData_sharp_degree]
  simp

theorem wickPrecedingData_contract (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (v:WickPrecedingData d J L) (ξ:Reused.Fk (Fin d))
    (hprev:∀ a≤L,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J a*‖gradeEmbed w‖) :
    ‖wickPrecedingData_op b B hB hJ v ξ‖≤1 :=
  wickPrecedingLetter_contract b B hB hJ v.degree_global v.raw v.norm_le ξ (hprev _ v.degree_le _)

theorem wickBoundedWord_eq_prod (b:ℝ) (xs:List (WickBoundedLetter d J)) :
    wickBoundedWord b xs=(xs.map (fun u=>wickFock b (gradeEmbed u.coeff))).prod := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [wickBoundedWord,List.map_cons,List.prod_cons,ih]

theorem wickPrecedingData_word_prod (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (xs:List (WickPrecedingData d J L)) :
    (xs.map (wickPrecedingData_op b B hB hJ)).prod=
      wickBoundedWord b (xs.map (wickPrecedingData_letter B hB hJ)) := by
  rw [wickBoundedWord_eq_prod,List.map_map]
  rfl

end
end YangEvenCuts
