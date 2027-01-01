import YangEvenCuts.MajoranaHistory

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def scaleMajoranaInput (a:ℝ) (p:MajoranaInput d) : MajoranaInput d := (a*p.1,p.2)

theorem majoranaDilationProduct_scale (a:ℝ) (L:List (MajoranaInput d)) :
    majoranaDilationProduct (L.map (scaleMajoranaInput a))=fockD (fun _=>a) (majoranaDilationProduct L) := by
  induction L with
  | nil => simp [majoranaDilationProduct]
  | cons p L ih =>
    have hp:fockD (fun _=>(scaleMajoranaInput a p).1) (majoranaMomentFock (scaleMajoranaInput a p).2)=
      fockD (fun _=>a) (fockD (fun _=>p.1) (majoranaMomentFock p.2)) := by
      rw [← mul_apply_eq_comp,fockD_mul]; rfl
    cases L with
    | nil => exact hp
    | cons q R =>
      change wedgeFock (fockD (fun _=>(scaleMajoranaInput a p).1) (majoranaMomentFock (scaleMajoranaInput a p).2))
        (majoranaDilationProduct ((q::R).map (scaleMajoranaInput a)))=_
      rw [hp,ih]
      exact (fockD_wedge _ _ _).symm

theorem majoranaDilationProduct_append_single (L:List (MajoranaInput d)) (p:MajoranaInput d) (hn:L≠[]) :
    majoranaDilationProduct (L++[p])=wedgeFock (majoranaDilationProduct L) (fockD (fun _=>p.1) (majoranaMomentFock p.2)) := by
  induction L with
  | nil => contradiction
  | cons q L ih =>
    cases L with
    | nil => rfl
    | cons r R =>
      change wedgeFock (fockD (fun _=>q.1) (majoranaMomentFock q.2)) (majoranaDilationProduct ((r::R)++[p]))=_
      rw [ih (by simp)]
      exact (wedgeFock_assoc _ _ _).symm

noncomputable def historyRow (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) : ℕ→List (MajoranaInput d)
  | 0=>[(1,f 0)]
  | m+1=>(historyRow f θ m).map (scaleMajoranaInput (Real.cos (θ m))) ++ [(Real.sin (θ m),f (m+1))]

theorem historyRow_nonempty (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) :
    historyRow f θ m≠[] := by cases m <;> simp [historyRow]

theorem historyRow_length (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) :
    (historyRow f θ m).length=m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [historyRow,ih]

theorem historyRow_even (f:ℕ→Reused.Fk (Fin d)) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ) (m:ℕ) :
    ∀p∈historyRow f θ m,IsEvenFock p.2 := by
  induction m with
  | zero => intro p hp; simp [historyRow] at hp; subst p; exact hf 0
  | succ m ih =>
    intro p hp
    simp only [historyRow,List.mem_append,List.mem_map,List.mem_singleton] at hp
    rcases hp with ⟨q,hq,rfl⟩|rfl
    · exact ih q hq
    · exact hf _

theorem historyRow_unit (f:ℕ→Reused.Fk (Fin d)) (hf:∀ k,‖f k‖=1) (θ:ℕ→ℝ) (m:ℕ) :
    ∀p∈historyRow f θ m,‖p.2‖=1 := by
  induction m with
  | zero => intro p hp; simp [historyRow] at hp; subst p; exact hf 0
  | succ m ih =>
    intro p hp
    simp only [historyRow,List.mem_append,List.mem_map,List.mem_singleton] at hp
    rcases hp with ⟨q,hq,rfl⟩|rfl
    · exact ih q hq
    · exact hf _

theorem historyRow_sum (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) :
    ((historyRow f θ m).map (fun p=>p.1^2/2)).sum=1/2 := by
  induction m with
  | zero => norm_num [historyRow]
  | succ m ih =>
    rw [historyRow,List.map_append,List.sum_append,List.map_map]
    have he: (List.map ((fun p:MajoranaInput d=>p.1^2/2) ∘ scaleMajoranaInput (Real.cos (θ m))) (historyRow f θ m))=
      ((historyRow f θ m).map (fun p=>p.1^2/2)).map (fun x=>Real.cos (θ m)^2*x) := by
      rw [List.map_map]
      congr 1
      funext p
      simp [scaleMajoranaInput]
      ring
    rw [he,List.sum_map_mul_left]; rw [show List.map (fun x:ℝ=>x) ((historyRow f θ m).map (fun p=>p.1^2/2))=((historyRow f θ m).map (fun p=>p.1^2/2)) by simpa using List.map_id (List.map (fun p:MajoranaInput d=>p.1^2/2) (historyRow f θ m)),ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    nlinarith [Real.sin_sq_add_cos_sq (θ m)]

theorem historyMoment_row (f:ℕ→Reused.Fk (Fin d)) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ) (m:ℕ) :
    historyMoment f θ m=majoranaDilationProduct (historyRow f θ m) := by
  induction m with
  | zero =>
    rw [historyMoment_zero]
    change majoranaMomentFock (f 0)=fockD (fun _=>1) (majoranaMomentFock (f 0))
    rw [fockD_one,one_apply_eq_self]
  | succ m ih =>
    rw [historyMoment_succ f hf,ih,historyRow,majoranaDilationProduct_append_single _ _ (by simpa using historyRow_nonempty f θ m),majoranaDilationProduct_scale]

theorem historyProbability_row (g:Reused.Fk (Fin d)) (f:ℕ→Reused.Fk (Fin d)) (hg:IsEvenFock g) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ) (m:ℕ) :
    (historyProbability g f θ m:ℂ)=((2:ℂ)^d)⁻¹*⟪majoranaMomentFock g,majoranaDilationProduct (historyRow f θ m)⟫_ℂ := by
  rw [historyProbability_moment g f hg hf,historyMoment_row f hf]

end
end YangEvenCuts
