import YangEvenCuts.MajoranaZeroRows
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
variable {d:ℕ}

noncomputable def majoranaPrefixNorm (h:ℕ→ℝ) (m:ℕ):ℝ:=
  Real.sqrt (∑ j∈Finset.range (m+1),h j^2)

theorem majoranaPrefixNorm_nonneg (h:ℕ→ℝ) (m:ℕ):0≤majoranaPrefixNorm h m:=Real.sqrt_nonneg _

theorem majoranaPrefixNorm_sq (h:ℕ→ℝ) (m:ℕ):
    (majoranaPrefixNorm h m)^2=∑ j∈Finset.range (m+1),h j^2:=Real.sq_sqrt (by positivity)

theorem majoranaPrefixNorm_succ (h:ℕ→ℝ) (m:ℕ):
    (majoranaPrefixNorm h (m+1))^2=(majoranaPrefixNorm h m)^2+h (m+1)^2:=by
  rw [majoranaPrefixNorm_sq,majoranaPrefixNorm_sq,Finset.sum_range_succ]

noncomputable def majoranaPrefixAngle (h:ℕ→ℝ) (m:ℕ):ℝ:=
  Real.arcsin (h (m+1)/majoranaPrefixNorm h (m+1))

theorem majoranaPrefixAngle_components (h:ℕ→ℝ) (m:ℕ):
    majoranaPrefixNorm h (m+1)*Real.cos (majoranaPrefixAngle h m)=majoranaPrefixNorm h m ∧
    majoranaPrefixNorm h (m+1)*Real.sin (majoranaPrefixAngle h m)=h (m+1):=by
  let A:=majoranaPrefixNorm h (m+1)
  let B:=majoranaPrefixNorm h m
  let x:=h (m+1)
  have hA:0≤A:=majoranaPrefixNorm_nonneg _ _
  have hB:0≤B:=majoranaPrefixNorm_nonneg _ _
  have he:A^2=B^2+x^2:=majoranaPrefixNorm_succ h m
  change A*Real.cos (Real.arcsin (x/A))=B∧A*Real.sin (Real.arcsin (x/A))=x
  by_cases hz:A=0
  · have hx:x=0:=by nlinarith [sq_nonneg B,sq_nonneg x]
    have hb:B=0:=by nlinarith [sq_nonneg B,sq_nonneg x]
    simp [hz,hx,hb]
  · have hpos:0<A:=lt_of_le_of_ne hA (Ne.symm hz)
    have hx:|x|≤A:=by
      apply le_of_sq_le_sq _ hA
      rw [sq_abs]
      nlinarith [sq_nonneg B]
    have hm:-1≤x/A:=(le_div_iff₀ hpos).mpr (by linarith [(abs_le.mp hx).1])
    have hp:x/A≤1:=(div_le_iff₀ hpos).mpr (by linarith [(abs_le.mp hx).2])
    have hs:Real.sin (Real.arcsin (x/A))=x/A:=Real.sin_arcsin hm hp
    have Hsin:A*Real.sin (Real.arcsin (x/A))=x:=by rw [hs]; field_simp
    refine ⟨?_,Hsin⟩
    have Hcos:0≤A*Real.cos (Real.arcsin (x/A)):=mul_nonneg hA
      (Real.cos_nonneg_of_mem_Icc (Real.arcsin_mem_Icc _))
    have Hsq:(A*Real.cos (Real.arcsin (x/A)))^2=B^2:=by
      have H:=Real.sin_sq_add_cos_sq (Real.arcsin (x/A))
      have HH:=congrArg (fun y:ℝ=>A^2*y) H
      have Hsin2:=congrArg (fun y:ℝ=>y^2) Hsin
      ring_nf at HH Hsin2 ⊢
      nlinarith only [HH,Hsin2,he]
    exact le_antisymm (le_of_sq_le_sq Hsq.le hB) (le_of_sq_le_sq Hsq.ge Hcos)

theorem scaleMajoranaInput_comp (a b:ℝ) (p:MajoranaInput d):
    scaleMajoranaInput a (scaleMajoranaInput b p)=scaleMajoranaInput (a*b) p:=by
  cases p
  simp [scaleMajoranaInput,mul_assoc]

/-- Any nonnegative row, normalized on each prefix, arises from the physical successive mixing. -/
theorem historyRow_realize_scaled (h:ℕ→ℝ) (hh:0≤h 0) (f:ℕ→Reused.Fk (Fin d)) (m:ℕ):
    (historyRow f (majoranaPrefixAngle h) m).map (scaleMajoranaInput (majoranaPrefixNorm h m))=
      (List.range (m+1)).map (fun j=>(h j,f j)):=by
  induction m with
  | zero =>
    have H:majoranaPrefixNorm h 0=h 0:=by simp [majoranaPrefixNorm,Real.sqrt_sq hh]
    simp [historyRow,scaleMajoranaInput,H]
  | succ m ih =>
    rw [historyRow,List.map_append,List.map_map,List.range_succ,List.map_append]
    have he:(scaleMajoranaInput (d:=d) (majoranaPrefixNorm h (m+1))) ∘
      scaleMajoranaInput (Real.cos (majoranaPrefixAngle h m))=
      scaleMajoranaInput (majoranaPrefixNorm h m) :=by
      funext p
      rw [Function.comp_apply,scaleMajoranaInput_comp,(majoranaPrefixAngle_components h m).1]
    rw [he,ih]
    simp only [List.map_cons,List.map_nil,scaleMajoranaInput,(majoranaPrefixAngle_components h m).2]

theorem historyRow_realize (h:ℕ→ℝ) (hh:0≤h 0) (f:ℕ→Reused.Fk (Fin d)) (m:ℕ)
    (hn:∑ j∈Finset.range (m+1),h j^2=1):
    historyRow f (majoranaPrefixAngle h) m=(List.range (m+1)).map (fun j=>(h j,f j)):=by
  have H:majoranaPrefixNorm h m=1:=by unfold majoranaPrefixNorm; rw [hn,Real.sqrt_one]
  have he:=historyRow_realize_scaled h hh f m
  rw [H] at he
  have hmap:(scaleMajoranaInput (1:ℝ):MajoranaInput d→MajoranaInput d)=id:=by funext p; cases p; simp [scaleMajoranaInput]
  rwa [hmap,List.map_id] at he

theorem majorana_arbitrary_row_projection (h:ℕ→ℝ) (hh:0≤h 0) (f:ℕ→Reused.Fk (Fin d)) (m:ℕ)
    (hn:∑ j∈Finset.range (m+1),h j^2=1)
    (g:Reused.Fk (Fin d)) (hg:IsEvenFock g) (hgn:‖g‖=1)
    (hf:∀ k,IsEvenFock (f k)) (hfn:∀k,‖f k‖=1):
    let L:=(List.range (m+1)).map (fun j=>(h j,f j))
    (historyProbability g f (majoranaPrefixAngle h) m:ℂ)=((2:ℂ)^d)⁻¹*⟪majoranaMomentFock g,majoranaDilationProduct L⟫_ℂ ∧
    historyProbability g f (majoranaPrefixAngle h) m≤
      Real.sqrt ((L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod) :=by
  dsimp only
  have hrow:=historyRow_realize h hh f m hn
  refine ⟨?_,?_⟩
  · rw [historyProbability_row g f hg hf,hrow]
  · have H:=historyProbability_bound_all g f hg hgn hf hfn (majoranaPrefixAngle h) m
    rwa [historyReturnProduct,hrow] at H

end YangEvenCuts
