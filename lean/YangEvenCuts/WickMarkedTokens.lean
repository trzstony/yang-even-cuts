import YangEvenCuts.WickMarkedTelescoping

namespace YangEvenCuts
section
variable {F κ ι X:Type*}

/-- Each marked pair has two separate tokens indexed by its sample position
and direction. Fixed tokens have distinct identifiers independent of the
sample values. -/
abbrev WickMarkedToken (F κ:Type*) := F ⊕ (κ×Bool)

def wickTokenFixed : WickMarkedToken F κ→Bool
  | .inl _=>true
  | .inr _=>false

def wickTokenEval (fixed:F→X) (marked:ι→Bool→X) (sample:κ→ι) :
    WickMarkedToken F κ→X
  | .inl i=>fixed i
  | .inr (i,b)=>marked (sample i) b

def wickTokenLabels (x:WickMarkedToken F κ) : List κ :=
  match x with
  | .inl _=>[]
  | .inr (i,_)=>[i]

theorem wickTokenLabels_length (x:WickMarkedToken F κ) : (wickTokenLabels x).length≤1:=by cases x <;> simp [wickTokenLabels]

def wickTokenTouched (x y:WickMarkedToken F κ) [DecidableEq κ] : Finset κ :=
  (wickTokenLabels x++wickTokenLabels y).toFinset

theorem wickTokenTouched_card_le [DecidableEq κ] (x y:WickMarkedToken F κ) :
    (wickTokenTouched x y).card≤2 := by
  have h:=List.toFinset_card_le (l:=wickTokenLabels x++wickTokenLabels y)
  unfold wickTokenTouched
  simp only [List.length_append] at h
  have hx:=wickTokenLabels_length x
  have hy:=wickTokenLabels_length y
  omega

theorem wickTokenTouched_nonempty [DecidableEq κ] (x y:WickMarkedToken F κ)
    (h:wickTokenFixed x=false∨wickTokenFixed y=false) : (wickTokenTouched x y).Nonempty := by
  cases x <;> cases y
  · simp [wickTokenFixed] at h
  · rename_i z i
    exact ⟨i.1,by simp [wickTokenTouched,wickTokenLabels]⟩
  · rename_i z i
    exact ⟨z.1,by simp [wickTokenTouched,wickTokenLabels]⟩
  · rename_i z i
    exact ⟨z.1,by simp [wickTokenTouched,wickTokenLabels]⟩

section
variable (p:κ→Prop) [DecidablePred p]

def wickTokenReclassify :
    WickMarkedToken F κ→WickMarkedToken (F⊕({i:κ // p i}×Bool)) {i:κ // ¬p i}
  | .inl i=>.inl (.inl i)
  | .inr (i,b)=>if h:p i then .inl (.inr (⟨i,h⟩,b)) else .inr (⟨i,h⟩,b)

def wickTokenRestore :
    WickMarkedToken (F⊕({i:κ // p i}×Bool)) {i:κ // ¬p i}→WickMarkedToken F κ
  | .inl (.inl i)=>.inl i
  | .inl (.inr (i,b))=>.inr (i.val,b)
  | .inr (i,b)=>.inr (i.val,b)

theorem wickTokenRestore_reclassify (x:WickMarkedToken F κ) :
    wickTokenRestore p (wickTokenReclassify p x)=x := by
  cases x with
  | inl i=>rfl
  | inr t=>rcases t with ⟨i,b⟩; by_cases h:p i <;> simp [wickTokenReclassify,wickTokenRestore,h]

theorem wickTokenReclassify_injective : Function.Injective (wickTokenReclassify (F:=F) p) :=
  Function.LeftInverse.injective (wickTokenRestore_reclassify p)

def wickTokenFixedExtension (fixed:F→X) (marked:ι→Bool→X) (x:{i:κ // p i}→ι) :
    F⊕({i:κ // p i}×Bool)→X :=
  Sum.elim fixed (fun (i,b)=>marked (x i) b)

variable [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem wickTokenEval_reclassify (fixed:F→X) (marked:ι→Bool→X)
    (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) (t:WickMarkedToken F κ) :
    wickTokenEval (wickTokenFixedExtension p fixed marked x) marked y (wickTokenReclassify p t)=
      wickTokenEval fixed marked (wickConditionalJoin p x y) t := by
  cases t with
  | inl i=>rfl
  | inr t=>
    rcases t with ⟨i,b⟩
    by_cases hi:p i
    · have hh:=wickConditionalJoin_pos p x y ⟨i,hi⟩
      simp [wickTokenReclassify,hi,wickTokenEval,wickTokenFixedExtension,hh]
    · have hh:=wickConditionalJoin_neg p x y ⟨i,hi⟩
      simp [wickTokenReclassify,hi,wickTokenEval,wickTokenFixedExtension,hh]

theorem wickTokenReclassify_untouched (i:{i:κ // ¬p i}) (b:Bool) :
    wickTokenReclassify (F:=F) p (.inr (i.val,b))=.inr (i,b) := by
  simp [wickTokenReclassify,i.property]

theorem wickTokenReclassify_removed (i:{i:κ // p i}) (b:Bool) :
    wickTokenReclassify (F:=F) p (.inr (i.val,b))=.inl (.inr (i,b)) := by
  simp [wickTokenReclassify,i.property]

end
end
end YangEvenCuts
