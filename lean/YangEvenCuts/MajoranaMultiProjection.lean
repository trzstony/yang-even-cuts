import YangEvenCuts.MajoranaMixing

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d e:ℕ}

theorem multi_blockUnion_insert_left (S:Finset (Fin d)) (T:Finset (Fin e)) (i:Fin d) :
    insert (Fin.castAdd e i) (blockUnion S T)=blockUnion (insert i S) T := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_left,Fin.castAdd_inj]
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_right,show Fin.natAdd d j≠Fin.castAdd e i from (castAdd_ne_natAdd i j).symm,false_or]

theorem multi_blockUnion_erase_left (S:Finset (Fin d)) (T:Finset (Fin e)) (i:Fin d) :
    (blockUnion S T).erase (Fin.castAdd e i)=blockUnion (S.erase i) T := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_left]
    rw [ne_eq,Fin.castAdd_inj]
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_right]
    exact and_iff_right (castAdd_ne_natAdd i j).symm

theorem multi_sg_block_left (S:Finset (Fin d)) (T:Finset (Fin e)) (i:Fin d) :
    Reused.sg (Fin.castAdd e i) (blockUnion S T)=Reused.sg i S := by
  have he:=shuffleSign_blockUnion ({i}:Finset (Fin d)) S (J:=∅) (L:=T)
  have hsingle:blockUnion ({i}:Finset (Fin d)) (∅:Finset (Fin e))={Fin.castAdd e i}:=by
    simp [blockUnion]
  rw [hsingle] at he
  simp only [shuffleSign_prod_sg,Finset.prod_singleton,Finset.prod_empty,Finset.card_empty,
    zero_mul,pow_zero,mul_one] at he
  exact he

def multiLabelLeft (j:Fin (d+d)):Fin ((d+e)+(d+e)):=
  Fin.addCases (fun k=>Fin.castAdd (d+e) (Fin.castAdd e k)) (fun k=>Fin.natAdd (d+e) (Fin.castAdd e k)) j

noncomputable def multiLeftWord (L:List (Fin (d+d))):MajoranaOp (d+e):=
  match L with
  | []=>1
  | j::L=>majorana (d+e) (multiLabelLeft (e:=e) j)*multiLeftWord L

noncomputable def multiOutputSlice (z:Reused.Fk (Fin (d+e))) (T:Finset (Fin e)) : Reused.Fk (Fin d) :=
  WithLp.toLp 2 (fun S=>z (blockUnion S T))

theorem multiOutputSlice_ann_left (z:Reused.Fk (Fin (d+e))) (T:Finset (Fin e)) (i:Fin d) :
    multiOutputSlice (Reused.ann (Fin.castAdd e i) z) T=Reused.ann i (multiOutputSlice z T) := by
  ext S
  change Reused.ann (Fin.castAdd e i) z (blockUnion S T)=_
  simp only [Reused.ann_apply,blockUnion_mem_left]
  by_cases h:i∈S
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,multi_blockUnion_insert_left,multi_sg_block_left]
    rfl

theorem multiOutputSlice_cre_left (z:Reused.Fk (Fin (d+e))) (T:Finset (Fin e)) (i:Fin d) :
    multiOutputSlice (Reused.cre (Fin.castAdd e i) z) T=Reused.cre i (multiOutputSlice z T) := by
  ext S
  change Reused.cre (Fin.castAdd e i) z (blockUnion S T)=_
  simp only [Reused.cre_apply,blockUnion_mem_left]
  by_cases h:i∈S
  · rw [ite_eq_left h,ite_eq_left h,multi_blockUnion_erase_left,multi_sg_block_left]
    rfl
  · simp [h]

noncomputable def multiOutputSliceLinear (T:Finset (Fin e)) :
    Reused.Fk (Fin (d+e)) →ₗ[ℂ] Reused.Fk (Fin d) where
  toFun z:=multiOutputSlice z T
  map_add' x y:=by ext S; rfl
  map_smul' a x:=by ext S; rfl

theorem multiOutputSlice_majorana_left (z:Reused.Fk (Fin (d+e))) (T:Finset (Fin e)) (j:Fin (d+d)) :
    multiOutputSlice (majorana (d+e) (multiLabelLeft (e:=e) j) z) T=majorana d j (multiOutputSlice z T) := by
  change multiOutputSliceLinear T (majorana (d+e) (multiLabelLeft (e:=e) j) z)=_
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [multiLabelLeft,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,LinearMap.add_apply,map_add]
    change multiOutputSlice (Reused.cre (Fin.castAdd e k) z) T + multiOutputSlice (Reused.ann (Fin.castAdd e k) z) T=_
    rw [multiOutputSlice_cre_left,multiOutputSlice_ann_left]
  · intro k
    simp only [multiLabelLeft,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,
      LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub]
    change Complex.I • (multiOutputSlice (Reused.cre (Fin.castAdd e k) z) T - multiOutputSlice (Reused.ann (Fin.castAdd e k) z) T)=_
    rw [multiOutputSlice_cre_left,multiOutputSlice_ann_left]

theorem multiOutputSlice_word (z:Reused.Fk (Fin (d+e))) (T:Finset (Fin e)) (L:List (Fin (d+d))) :
    multiOutputSlice (multiLeftWord (e:=e) L z) T=majoranaWord L (multiOutputSlice z T) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change multiOutputSlice (majorana (d+e) (multiLabelLeft (e:=e) j) (multiLeftWord (e:=e) L z)) T=_
    rw [multiOutputSlice_majorana_left,ih]; rfl

theorem multiOutputSlice_inner_sum (z w:Reused.Fk (Fin (d+e))) :
    ⟪z,w⟫_ℂ=∑ T:Finset (Fin e),⟪multiOutputSlice z T,multiOutputSlice w T⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  calc
    _ = ∑ P:Finset (Fin d)×Finset (Fin e), w (blockUnion P.1 P.2)*star (z (blockUnion P.1 P.2)) :=
      Fintype.sum_equiv (blockSetEquiv d e) _ _ (fun S=>by rw [show (blockUnion (blockSetEquiv d e S).1 (blockSetEquiv d e S).2)=S from blockUnion_split S]; rfl)
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl

/-- Born probability of the rank-one projection onto f in the first block,
    with the second block ignored. No assumption on the total vector z. -/
noncomputable def multiOutputProbability (f:Reused.Fk (Fin d)) (z:Reused.Fk (Fin (d+e))) : ℝ :=
  ∑ T:Finset (Fin e),‖⟪f,multiOutputSlice z T⟫_ℂ‖^2

theorem multiOutputProbability_majorana (f:Reused.Fk (Fin d)) (z:Reused.Fk (Fin (d+e))) :
    (multiOutputProbability f z:ℂ) =
      ((2:ℂ)^d)⁻¹ * ∑ S:Finset (Fin (d+d)),star ⟪f,majoranaMonomial S f⟫_ℂ *
        ⟪z,multiLeftWord (e:=e) (S.sort (·≤·)) z⟫_ℂ := by
  unfold multiOutputProbability
  push_cast
  simp only [majoranaProjector_overlap,← Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg (fun t:ℂ=>((2:ℂ)^d)⁻¹*t)
  apply Finset.sum_congr rfl
  intro S _
  rw [multiOutputSlice_inner_sum,← Finset.mul_sum]
  simp only [multiOutputSlice_word,majoranaMonomial]


theorem multiLeftWord_pullback (U:MajoranaOp (d+e))
    (hU:star U*U=1) (hU':U*star U=1) (L:List (Fin (d+d))):
    star U*multiLeftWord (e:=e) L*U=
      (L.map (fun j=>star U*majorana (d+e) (multiLabelLeft (e:=e) j)*U)).prod:=by
  induction L with
  | nil => simpa [multiLeftWord] using hU
  | cons j L ih =>
    rw [multiLeftWord,List.map_cons,List.prod_cons,←ih]
    calc
      _=star U*majorana (d+e) (multiLabelLeft (e:=e) j)*(U*star U)*multiLeftWord (e:=e) L*U:=by
        rw [hU',mul_one]; noncomm_ring
      _=_:=by noncomm_ring

theorem multiOutputProbability_pullback (g:Reused.Fk (Fin d)) (X:Reused.Fk (Fin (d+e)))
    (U:MajoranaOp (d+e)) (hU:star U*U=1) (hU':U*star U=1):
    (multiOutputProbability g (U X):ℂ)=
      ((2:ℂ)^d)⁻¹*∑ S:Finset (Fin (d+d)),star ⟪g,majoranaMonomial S g⟫_ℂ*
        ⟪X,((S.sort (·≤·)).map (fun j=>star U*majorana (d+e) (multiLabelLeft (e:=e) j)*U)).prod X⟫_ℂ:=by
  rw [multiOutputProbability_majorana]
  apply congrArg (fun z:ℂ=>((2:ℂ)^d)⁻¹*z)
  apply Finset.sum_congr rfl
  intro S _
  rw [←multiLeftWord_pullback U hU hU',mul_apply_eq_comp,mul_apply_eq_comp,
    LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]

/-- The marginal probability is determined by the pullback of only the first
output's Majorana labels: the other rows of the mixing are immaterial. -/
theorem multiOutputProbability_same_pullback (g:Reused.Fk (Fin d)) (X:Reused.Fk (Fin (d+e)))
    (U V:MajoranaOp (d+e)) (hU:star U*U=1) (hU':U*star U=1)
    (hV:star V*V=1) (hV':V*star V=1)
    (h:∀ j:Fin (d+d),star U*majorana (d+e) (multiLabelLeft (e:=e) j)*U=
      star V*majorana (d+e) (multiLabelLeft (e:=e) j)*V):
    multiOutputProbability g (U X)=multiOutputProbability g (V X):=by
  apply Complex.ofReal_injective
  rw [multiOutputProbability_pullback g X U hU hU',multiOutputProbability_pullback g X V hV hV']
  simp_rw [h]

end
end YangEvenCuts
