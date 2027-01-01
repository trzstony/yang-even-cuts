import YangEvenCuts.WickMarkedResidualTokens

namespace YangEvenCuts
section
variable {F κ:Type*} [DecidableEq κ] [Fintype κ]

theorem wickTokenTouched_left (a b:WickMarkedToken F κ) {i:κ}
    (h:i∈wickTokenLabels a) : i∈wickTokenTouched a b := by
  simp [wickTokenTouched,h]

theorem wickTokenTouched_right (a b:WickMarkedToken F κ) {i:κ}
    (h:i∈wickTokenLabels b) : i∈wickTokenTouched a b := by
  simp [wickTokenTouched,h]

theorem wickResidualTokenWord_valid (P Q:List (WickMarkedToken F κ)) (a b:WickMarkedToken F κ)
    (h:WickTokenValid (P++a::b::Q)) :
    WickTokenValid (wickResidualTokenWord (fun i=>i∈wickTokenTouched a b) P Q) := by
  have hn:(P++Q).Nodup:=by
    exact List.Sublist.nodup ((List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))).append_left P) h.1
  refine ⟨wickResidualTokenWord_nodup _ P Q hn,wickResidualTokenWord_contains _ P Q ?_⟩
  intro i dir
  have hm:=h.2 i.val dir
  have hneA:Sum.inr (i.val,dir)≠a:=by
    intro he
    apply i.property
    have ht:=congrArg wickTokenLabels he
    exact wickTokenTouched_left a b (ht ▸ (by simp [wickTokenLabels] : i.val∈wickTokenLabels (Sum.inr (i.val,dir):WickMarkedToken F κ)))
  have hneB:Sum.inr (i.val,dir)≠b:=by
    intro he
    apply i.property
    have ht:=congrArg wickTokenLabels he
    exact wickTokenTouched_right a b (ht ▸ (by simp [wickTokenLabels] : i.val∈wickTokenLabels (Sum.inr (i.val,dir):WickMarkedToken F κ)))
  simpa [List.mem_append,List.mem_cons,hneA,hneB] using hm

theorem wickTouched_complement_card (a b:WickMarkedToken F κ)
    (h:wickTokenFixed a=false∨wickTokenFixed b=false) :
    Fintype.card {i:κ // i∉wickTokenTouched a b}=Fintype.card κ-1 ∨
    Fintype.card {i:κ // i∉wickTokenTouched a b}=Fintype.card κ-2 := by
  have hC:=wickTokenTouched_card_le a b
  have hne:=Finset.card_pos.mpr (wickTokenTouched_nonempty a b h)
  have he:Fintype.card {i:κ // i∈wickTokenTouched a b}=(wickTokenTouched a b).card:=Fintype.card_coe _
  have hh:=Fintype.card_subtype_compl (p:=fun i:κ=>i∈wickTokenTouched a b)
  rw [he] at hh
  omega

theorem wickTouched_complement_lt (a b:WickMarkedToken F κ)
    (h:wickTokenFixed a=false∨wickTokenFixed b=false) :
    Fintype.card {i:κ // i∉wickTokenTouched a b}<Fintype.card κ := by
  have hne:=Finset.card_pos.mpr (wickTokenTouched_nonempty a b h)
  have he:Fintype.card {i:κ // i∈wickTokenTouched a b}=(wickTokenTouched a b).card:=Fintype.card_coe _
  have hh:=Fintype.card_subtype_compl (p:=fun i:κ=>i∈wickTokenTouched a b)
  rw [he] at hh
  have hle:=Finset.card_le_univ (wickTokenTouched a b)
  omega

end
end YangEvenCuts
