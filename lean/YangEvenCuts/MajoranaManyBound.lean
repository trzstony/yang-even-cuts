import YangEvenCuts.MajoranaMomentDilation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
abbrev MajoranaInput (d:ℕ) := ℝ × Reused.Fk (Fin d)

noncomputable def majoranaFractionInput (p:MajoranaInput d) : FractionInput (d+d) :=
  (p.1^2/2,fockD (fun _=>p.1*fractionV (1/2)/fractionV (p.1^2/2)) (majoranaMomentFock p.2))

noncomputable def majoranaDilationProduct (L:List (MajoranaInput d)) : Reused.Fk (Fin (d+d)) :=
  match L with
  | []=>0
  | [p]=>fockD (fun _=>p.1) (majoranaMomentFock p.2)
  | p::q::R=>wedgeFock (fockD (fun _=>p.1) (majoranaMomentFock p.2)) (majoranaDilationProduct (q::R))

theorem majoranaFraction_weighted (L:List (MajoranaInput d))
    (hv:∀ p∈L,0<p.1^2/2 ∧ p.1^2/2≤1/2) :
    fractionWeightedProduct (L.map majoranaFractionInput)=
      fockD (fun _=>fractionV (1/2)) (majoranaDilationProduct L) := by
  induction L with
  | nil => simp [fractionWeightedProduct,majoranaDilationProduct]
  | cons p L ih =>
    have hp:=hv p (by simp)
    have hlocal:fockD (fun _=>fractionV (p.1^2/2)) (majoranaFractionInput p).2=
        fockD (fun _=>fractionV (1/2)) (fockD (fun _=>p.1) (majoranaMomentFock p.2)) := by
      change fockD _ (fockD _ _)=_
      rw [← mul_apply_eq_comp,fockD_mul,← mul_apply_eq_comp,fockD_mul]
      congr 2
      funext i
      field_simp [(fractionV_pos _ hp.1 (by linarith [hp.2])).ne']
      <;> ring
    cases L with
    | nil => exact hlocal
    | cons q R =>
      change wedgeFock (fockD (fun _=>fractionV (p.1^2/2)) (majoranaFractionInput p).2)
        (fractionWeightedProduct ((q::R).map majoranaFractionInput))=_
      rw [hlocal,ih (fun a ha=>hv a (List.mem_cons_of_mem _ ha))]
      exact (fockD_wedge _ _ _).symm

theorem majoranaFraction_sum (L:List (MajoranaInput d)) :
    fractionSum (L.map majoranaFractionInput)=(L.map (fun p=>p.1^2/2)).sum := by
  simp [fractionSum,List.map_map,majoranaFractionInput,Function.comp_def]

theorem majoranaFraction_valid (L:List (MajoranaInput d))
    (hv:∀ p∈L,0<p.1^2/2 ∧ IsEvenFock p.2) :
    validFractionInputs (L.map majoranaFractionInput) := by
  intro a ha
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
  exact ⟨(hv p hp).1,fockD_even _ _ (majoranaMomentFock_even p.2 (hv p hp).2)⟩

theorem majoranaFraction_scale (L:List (MajoranaInput d))
    (hv:∀ p∈L,0<p.1^2/2 ∧ p.1^2/2≤1/2 ∧ IsEvenFock p.2) :
    fractionScaleProd (L.map majoranaFractionInput)=
      (L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod := by
  unfold fractionScaleProd
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact halfFraction_local_norm_return p.2 (hv p hp).2.2 p.1 (hv p hp).1 (hv p hp).2.1

theorem majoranaMany_norm_bound (L:List (MajoranaInput d)) (hne:L≠[])
    (hv:∀ p∈L,0<p.1^2/2 ∧ p.1^2/2≤1/2 ∧ IsEvenFock p.2)
    (hs:(L.map (fun p=>p.1^2/2)).sum=1/2) :
    ‖majoranaDilationProduct L‖^2 ≤
      (2:ℝ)^d*(L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod := by
  have hh:=fractionNormalized_bound (L.map majoranaFractionInput)
    (by simpa using hne) (majoranaFraction_valid L (fun p hp=>⟨(hv p hp).1,(hv p hp).2.2⟩))
    (by rw [majoranaFraction_sum,hs]; norm_num)
  rw [fractionNormalizedProduct,majoranaFraction_sum,hs,majoranaFraction_weighted L (fun p hp=>⟨(hv p hp).1,(hv p hp).2.1⟩),
    ← mul_apply_eq_comp,fockD_mul] at hh
  simp only [inv_mul_cancel₀ (fractionV_pos (1/2) (by norm_num) (by norm_num)).ne',fockD_one,one_apply_eq_self] at hh
  rw [majoranaFraction_scale L hv,fracNormScale,pow_add,← mul_pow,← pow_two,Real.sq_sqrt (by norm_num)] at hh
  rw [div_eq_mul_inv,← inv_pow,show (1-(1/2:ℝ))⁻¹=2 by norm_num,mul_comm] at hh
  exact hh

theorem majoranaMany_overlap_bound (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hn:‖f‖=1)
    (L:List (MajoranaInput d)) (hne:L≠[])
    (hv:∀ p∈L,0<p.1^2/2 ∧ p.1^2/2≤1/2 ∧ IsEvenFock p.2)
    (hs:(L.map (fun p=>p.1^2/2)).sum=1/2) :
    ((2:ℝ)^d)⁻¹ * ‖⟪majoranaMomentFock f,majoranaDilationProduct L⟫_ℂ‖ ≤
      Real.sqrt ((L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod) := by
  have hh:=majoranaMany_norm_bound L hne hv hs
  have hB:=majoranaMomentFock_normSq f hf hn
  have hp:0<(2:ℝ)^d:=by positivity
  have hprod:0≤(L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod:=by
    apply nonneg_of_mul_nonneg_right _ hp
    exact (sq_nonneg _).trans hh
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt hprod]
  have hC:=pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (majoranaMomentFock f) (majoranaDilationProduct L)) 2
  rw [mul_pow,hB] at hC
  apply (mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hp.le) (sq_nonneg _)).trans
  apply le_of_eq
  field_simp

end
end YangEvenCuts
