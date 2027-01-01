import YangEvenCuts.WickMarkedTokens

namespace YangEvenCuts
section
variable {F κ ι X:Type*}

def WickTokenValid (L:List (WickMarkedToken F κ)) : Prop :=
  L.Nodup ∧ ∀ i:κ,∀ b:Bool,Sum.inr (i,b)∈L

theorem wickTokenValid_perm {L M:List (WickMarkedToken F κ)}
    (hp:L.Perm M) (hL:WickTokenValid L) : WickTokenValid M :=
  ⟨hp.nodup_iff.mp hL.1,fun i b=>hp.mem_iff.mp (hL.2 i b)⟩

def wickTokenFreshLift : WickMarkedToken F κ→WickMarkedToken (F⊕Bool) κ
  | .inl i=>.inl (.inl i)
  | .inr i=>.inr i

theorem wickTokenFreshLift_injective : Function.Injective (wickTokenFreshLift (F:=F) (κ:=κ)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [wickTokenFreshLift]

theorem wickTokenFreshLift_ne_new (x:WickMarkedToken F κ) (b:Bool) :
    wickTokenFreshLift x≠Sum.inl (Sum.inr b) := by cases x <;> simp [wickTokenFreshLift]

section
variable (p:κ→Prop) [DecidablePred p]
abbrev WickResidualFixed (F:Type*) (κ:Type*) (p:κ→Prop) := (F⊕({i:κ // p i}×Bool))⊕Bool

def wickResidualLift : WickMarkedToken F κ→WickMarkedToken (WickResidualFixed F κ p) {i:κ // ¬p i} :=
  wickTokenFreshLift ∘ wickTokenReclassify p

def wickResidualTokenWord (P Q:List (WickMarkedToken F κ)) :
    List (WickMarkedToken (WickResidualFixed F κ p) {i:κ // ¬p i}) :=
  P.map (wickResidualLift p) ++ [.inl (.inr false),.inl (.inr true)] ++ Q.map (wickResidualLift p)

theorem wickResidualTokenWord_length (P Q:List (WickMarkedToken F κ)) :
    (wickResidualTokenWord p P Q).length=P.length+2+Q.length := by
  simp [wickResidualTokenWord]; omega

theorem wickResidualLift_injective : Function.Injective (wickResidualLift (F:=F) p) :=
  wickTokenFreshLift_injective.comp (wickTokenReclassify_injective p)

theorem wickResidualLift_ne_new (x:WickMarkedToken F κ) (b:Bool) :
    wickResidualLift p x≠Sum.inl (Sum.inr b) := wickTokenFreshLift_ne_new _ _

theorem wickResidualTokenWord_nodup (P Q:List (WickMarkedToken F κ))
    (hn:(P++Q).Nodup) : (wickResidualTokenWord p P Q).Nodup := by
  obtain ⟨hP,hQ,hPQ⟩:=List.nodup_append.mp hn
  have hP':(P.map (wickResidualLift p)).Nodup:=hP.map (wickResidualLift_injective p)
  have hQ':(Q.map (wickResidualLift p)).Nodup:=hQ.map (wickResidualLift_injective p)
  unfold wickResidualTokenWord
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨hP',by simp,?_⟩,hQ',?_⟩
  · intro a ha b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> exact wickResidualLift_ne_new p t _
  · intro a ha b hb
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
    rcases List.mem_append.mp ha with hP|hnew
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hP
      intro he
      exact hPQ u hu v hv (wickResidualLift_injective p he)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with rfl|rfl <;> exact (wickResidualLift_ne_new p v _).symm

variable [Fintype κ] [DecidableEq κ]

theorem wickResidualTokenWord_contains (P Q:List (WickMarkedToken F κ))
    (h:∀ i:{i:κ // ¬p i},∀ b:Bool,Sum.inr (i.val,b)∈P++Q) :
    ∀ i:{i:κ // ¬p i},∀ b:Bool,Sum.inr (i,b)∈wickResidualTokenWord p P Q := by
  intro i b
  have he:wickResidualLift (F:=F) p (.inr (i.val,b))=.inr (i,b):=by
    unfold wickResidualLift
    rw [Function.comp_apply,wickTokenReclassify_untouched]
    rfl
  rw [←he]
  unfold wickResidualTokenWord
  rcases List.mem_append.mp (h i b) with hP|hQ
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hP))
  · exact List.mem_append_right _ (List.mem_map_of_mem hQ)

def wickResidualFixedEval (fixed:F→X) (marked:ι→Bool→X) (x:{i:κ // p i}→ι) (a b:X) :
    WickResidualFixed F κ p→X :=
  Sum.elim (wickTokenFixedExtension p fixed marked x) (fun t=>if t then b else a)

variable [Fintype ι] [DecidableEq ι]

theorem wickResidualLift_eval (fixed:F→X) (marked:ι→Bool→X)
    (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) (a b:X) (t:WickMarkedToken F κ) :
    wickTokenEval (wickResidualFixedEval p fixed marked x a b) marked y (wickResidualLift p t)=
      wickTokenEval fixed marked (wickConditionalJoin p x y) t := by
  rw [←wickTokenEval_reclassify p fixed marked x y t]
  unfold wickResidualLift
  simp only [Function.comp_apply]
  cases h:wickTokenReclassify p t <;> rfl

theorem wickResidualTokenWord_eval (fixed:F→X) (marked:ι→Bool→X)
    (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) (a b:X) (P Q:List (WickMarkedToken F κ)) :
    (wickResidualTokenWord p P Q).map (wickTokenEval (wickResidualFixedEval p fixed marked x a b) marked y)=
      P.map (wickTokenEval fixed marked (wickConditionalJoin p x y))++[a,b]++
      Q.map (wickTokenEval fixed marked (wickConditionalJoin p x y)) := by
  unfold wickResidualTokenWord
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil]
  have h:(wickTokenEval (wickResidualFixedEval p fixed marked x a b) marked y∘wickResidualLift p)=
      wickTokenEval fixed marked (wickConditionalJoin p x y):=funext (wickResidualLift_eval p fixed marked x y a b)
  rw [h]
  simp [wickTokenEval,wickResidualFixedEval]

end
end
end YangEvenCuts
