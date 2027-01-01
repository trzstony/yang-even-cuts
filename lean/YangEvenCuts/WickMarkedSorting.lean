import YangEvenCuts.WickSwapEndpoint

namespace YangEvenCuts
section
variable {X:Type*}

/-- A move swaps adjacent tokens, at least one of which is marked
(i.e. outside the fixed-token predicate). -/
inductive WickMarkedMove (fixed:X→Bool) : List X→List X→Prop where
  | adj (P Q:List X) (a b:X) (h:fixed a=false ∨ fixed b=false) :
      WickMarkedMove fixed (P++a::b::Q) (P++b::a::Q)

inductive WickMarkedPath (fixed:X→Bool) : ℕ→List X→List X→Prop where
  | nil (L:List X) : WickMarkedPath fixed 0 L L
  | cons {k L M N} (h:WickMarkedMove fixed L M) (rest:WickMarkedPath fixed k M N) :
      WickMarkedPath fixed (k+1) L N

theorem wickMarkedPath_trans {fixed:X→Bool} {k l:ℕ} {L M N:List X}
    (h:WickMarkedPath fixed k L M) (h':WickMarkedPath fixed l M N) :
    WickMarkedPath fixed (k+l) L N := by
  induction h with
  | nil => simpa using h'
  | cons step rest ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using WickMarkedPath.cons step (ih h')

theorem wickMarkedPath_prepend {fixed:X→Bool} {k:ℕ} {L M:List X}
    (h:WickMarkedPath fixed k L M) (P:List X) :
    WickMarkedPath fixed k (P++L) (P++M) := by
  induction h with
  | nil => exact WickMarkedPath.nil _
  | cons step rest ih =>
    apply WickMarkedPath.cons _ ih
    cases step with
    | adj R Q a b h =>
      simpa only [List.append_assoc] using WickMarkedMove.adj (fixed:=fixed) (P++R) Q a b h

theorem wickMarkedPath_single {fixed:X→Bool} {L M:List X}
    (h:WickMarkedMove fixed L M) : WickMarkedPath fixed 1 L M :=
  WickMarkedPath.cons h (WickMarkedPath.nil M)

theorem wickMarked_move_to_front (fixed:X→Bool) (x:X) (P Q:List X)
    (h:∀ a∈P,fixed a=false ∨ fixed x=false) :
    WickMarkedPath fixed P.length (P++x::Q) (x::(P++Q)) := by
  induction P with
  | nil => exact WickMarkedPath.nil _
  | cons a P ih =>
    have htail:∀ z∈P,fixed z=false ∨ fixed x=false:=fun z hz=>h z (List.mem_cons_of_mem _ hz)
    have hp:=wickMarkedPath_prepend (ih htail) [a]
    have hs:=wickMarkedPath_single (WickMarkedMove.adj (fixed:=fixed) [] (P++Q) a x (h a (List.mem_cons_self)))
    have hh:=wickMarkedPath_trans hp hs
    simpa using hh

theorem wickMarked_front_filter (fixed:X→Bool) (x:X) (P Q T:List X)
    (hn:(P++x::Q).Nodup)
    (hf:(P++x::Q).filter fixed=(x::T).filter fixed) :
    (∀ y∈P,fixed y=false ∨ fixed x=false) ∧
      (P++Q).filter fixed=T.filter fixed := by
  by_cases hx:fixed x=false
  · refine ⟨fun y hy=>Or.inr hx,?_⟩
    simpa [List.filter_append,hx] using hf
  · have hx':fixed x=true:=by cases h:fixed x <;> simp_all
    have hf':P.filter fixed++x::Q.filter fixed=x::T.filter fixed:=by
      simpa [List.filter_append,hx'] using hf
    have hP:P.filter fixed=[]:=by
      cases he:P.filter fixed with
      | nil=>rfl
      | cons y ys=>
        rw [he,List.cons_append] at hf'
        have hy:y=x:=(List.cons.inj hf').1
        have hxP:x∈P:=List.mem_of_mem_filter (by rw [he,←hy]; exact List.mem_cons_self)
        exact False.elim ((List.nodup_append.mp hn).2.2 x hxP x List.mem_cons_self rfl)
    refine ⟨?_,?_⟩
    · intro y hy
      left
      by_contra h
      have ht:fixed y=true:=by cases h':fixed y <;> simp_all
      have hm:y∈P.filter fixed:=List.mem_filter.mpr ⟨hy,ht⟩
      rw [hP] at hm
      exact List.not_mem_nil hm
    · rw [List.filter_append,hP,List.nil_append]
      rw [hP,List.nil_append] at hf'
      exact (List.cons.inj hf').2

/-- Stable sorting by marked adjacent swaps into any specified permutation
which preserves the relative order of fixed tokens. The move count is
at most the square of the word length. -/
theorem wickMarked_sort (fixed:X→Bool) (L T:List X)
    (hn:L.Nodup) (hp:L.Perm T) (hf:L.filter fixed=T.filter fixed) :
    ∃ k≤L.length^2,WickMarkedPath fixed k L T := by
  induction T generalizing L with
  | nil =>
    have hL:L=[]:=List.eq_nil_of_length_eq_zero (by simpa using hp.length_eq)
    subst L
    exact ⟨0,by simp,WickMarkedPath.nil _⟩
  | cons x T ih =>
    have hx:x∈L:=(hp.mem_iff).mpr List.mem_cons_self
    obtain ⟨P,Q,rfl,_⟩:=List.eq_append_cons_of_mem hx
    obtain ⟨hmove,hfilter⟩:=wickMarked_front_filter fixed x P Q T hn hf
    have hp':(x::(P++Q)).Perm (x::T):=(List.perm_middle.symm).trans hp
    have htail:(P++Q).Perm T:=List.Perm.cons_inv hp'
    have hn':(P++Q).Nodup:=(List.Perm.nodup_iff List.perm_middle.symm).mpr hn |>.of_cons
    obtain ⟨k,hk,hpath⟩:=ih (P++Q) hn' htail hfilter
    refine ⟨P.length+k,?_,wickMarkedPath_trans (wickMarked_move_to_front fixed x P Q hmove)
      (wickMarkedPath_prepend hpath [x])⟩
    simp only [List.length_append,List.length_cons] at hk ⊢
    nlinarith [Nat.zero_le P.length,Nat.zero_le Q.length]

end
end YangEvenCuts
