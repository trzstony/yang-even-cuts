import YangEvenCuts.MajoranaRepeatBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem majoranaMomentDilation_zero (f:Reused.Fk (Fin d)) (hf:‖f‖=1) :
    fockD (fun _=>0) (majoranaMomentFock f)=fockDelta ∅ := by
  ext S
  rw [fockD_apply,fockWeight_const]
  change (0:ℂ)^S.card*(majoranaMoment f S:ℂ)=_
  by_cases hs:S=∅
  · subst S
    rw [majoranaMoment_empty,hf]
    simp [fockDelta]
  · have hc:S.card≠0:=fun h=>hs (Finset.card_eq_zero.mp h)
    simp [fockDelta,hs,zero_pow hc]

noncomputable def majoranaDilationProductAll : List (MajoranaInput d)→Reused.Fk (Fin (d+d))
  | []=>fockDelta ∅
  | p::L=>wedgeFock (fockD (fun _=>p.1) (majoranaMomentFock p.2)) (majoranaDilationProductAll L)

theorem majoranaDilationProductAll_nonempty (L:List (MajoranaInput d)) (hn:L≠[]) :
    majoranaDilationProductAll L=majoranaDilationProduct L := by
  induction L with
  | nil => contradiction
  | cons p L ih =>
    cases L with
    | nil => exact wedgeFock_vacuum_right _
    | cons q R =>
      change wedgeFock _ (majoranaDilationProductAll (q::R))=_
      rw [ih (by simp)]
      rfl

noncomputable def nonzeroMajoranaRows (L:List (MajoranaInput d)) : List (MajoranaInput d) :=
  L.filter (fun p=>p.1≠0)

theorem nonzeroMajoranaRows_cons (p:MajoranaInput d) (L:List (MajoranaInput d)) :
    nonzeroMajoranaRows (p::L)=if p.1=0 then nonzeroMajoranaRows L else p::nonzeroMajoranaRows L := by
  classical
  by_cases hp:p.1=0 <;> simp [nonzeroMajoranaRows,hp]

theorem majoranaDilationProduct_remove_zero (L:List (MajoranaInput d))
    (hn:∀ p∈L,‖p.2‖=1) :
    majoranaDilationProductAll (nonzeroMajoranaRows L)=majoranaDilationProductAll L := by
  classical
  induction L with
  | nil => rfl
  | cons p L ih =>
    have ht:=ih (fun q hq=>hn q (List.mem_cons_of_mem _ hq))
    rw [nonzeroMajoranaRows_cons]
    by_cases hp:p.1=0
    · rw [if_pos hp]
      rw [ht]
      change _=wedgeFock (fockD (fun _=>p.1) (majoranaMomentFock p.2)) _
      rw [hp,majoranaMomentDilation_zero _ (hn p (by simp)),wedgeFock_vacuum_left]
    · rw [if_neg hp]
      change wedgeFock _ _=wedgeFock _ _
      rw [ht]

theorem nonzeroMajoranaRows_sum (L:List (MajoranaInput d)) :
    ((nonzeroMajoranaRows L).map (fun p=>p.1^2/2)).sum=(L.map (fun p=>p.1^2/2)).sum := by
  classical
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [nonzeroMajoranaRows_cons]
    by_cases hp:p.1=0
    · rw [if_pos hp]; simp [hp,ih]
    · rw [if_neg hp]; simp [hp,ih]

theorem nonzeroMajoranaRows_returns (L:List (MajoranaInput d)) (hn:∀p∈L,‖p.2‖=1) :
    ((nonzeroMajoranaRows L).map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod=
      (L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod := by
  classical
  induction L with
  | nil => rfl
  | cons p L ih =>
    have ht:=ih (fun q hq=>hn q (List.mem_cons_of_mem _ hq))
    rw [nonzeroMajoranaRows_cons]
    by_cases hp:p.1=0
    · rw [if_pos hp]; simp [hp,ht,majoranaRotationReturn_zero,hn p (by simp)]
    · rw [if_neg hp]; simp [hp,ht]

theorem majoranaMany_overlap_bound_all (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hn:‖f‖=1)
    (L:List (MajoranaInput d)) (hv:∀p∈L,p.1^2/2≤1/2 ∧ IsEvenFock p.2 ∧ ‖p.2‖=1)
    (hs:(L.map (fun p=>p.1^2/2)).sum=1/2) :
    ((2:ℝ)^d)⁻¹*‖⟪majoranaMomentFock f,majoranaDilationProduct L⟫_ℂ‖≤
      Real.sqrt ((L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod) := by
  classical
  let R:=nonzeroMajoranaRows L
  have hsum:(R.map (fun p=>p.1^2/2)).sum=1/2:=(nonzeroMajoranaRows_sum L).trans hs
  have hr:R≠[]:=by intro h; rw [h] at hsum; norm_num at hsum
  have hl:L≠[]:=by intro h; rw [h] at hs; norm_num at hs
  have hvalid:∀p∈R,0<p.1^2/2 ∧ p.1^2/2≤1/2 ∧ IsEvenFock p.2:=by
    intro p hp
    have he:=List.mem_filter.mp hp
    have hne:p.1≠0:=of_decide_eq_true he.2
    exact ⟨by positivity,(hv p he.1).1,(hv p he.1).2.1⟩
  have h:=majoranaMany_overlap_bound f hf hn R hr hvalid hsum
  have hprod:=majoranaDilationProduct_remove_zero L (fun p hp=>(hv p hp).2.2)
  rw [majoranaDilationProductAll_nonempty _ hr,majoranaDilationProductAll_nonempty _ hl] at hprod
  rw [← hprod,← nonzeroMajoranaRows_returns L (fun p hp=>(hv p hp).2.2)]
  exact h

theorem historyProbability_bound_all (g:Reused.Fk (Fin d)) (f:ℕ→Reused.Fk (Fin d))
    (hg:IsEvenFock g) (hgn:‖g‖=1) (hf:∀ k,IsEvenFock (f k)) (hfn:∀k,‖f k‖=1)
    (θ:ℕ→ℝ) (m:ℕ) : historyProbability g f θ m≤Real.sqrt (historyReturnProduct f θ m) := by
  let L:=historyRow f θ m
  have hv:∀p∈L,p.1^2/2≤1/2 ∧ IsEvenFock p.2 ∧ ‖p.2‖=1:=by
    intro p hp
    refine ⟨?_,historyRow_even f hf θ m p hp,historyRow_unit f hfn θ m p hp⟩
    rw [← historyRow_sum f θ m]
    exact List.single_le_sum (fun a ha=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha; positivity) _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hh:=majoranaMany_overlap_bound_all g hg hgn L hv (historyRow_sum f θ m)
  have he:=historyProbability_row g f hg hf θ m
  have hp:0≤historyProbability g f θ m:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hh': ‖(historyProbability g f θ m:ℂ)‖=((2:ℝ)^d)⁻¹*‖⟪majoranaMomentFock g,majoranaDilationProduct L⟫_ℂ‖:=by
    rw [he,norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hh'
  rw [hh']
  exact hh

end
end YangEvenCuts
