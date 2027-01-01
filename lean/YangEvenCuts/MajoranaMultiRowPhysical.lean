import YangEvenCuts.MajoranaMultiRows
import YangEvenCuts.MajoranaMultiPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

def multiOrbital (d:ℕ):(m:ℕ)→Fin m→Fin d→Fin (multiDim d m)
  | 0,j,_=>Fin.elim0 j
  | m+1,j,k=>Fin.cases (Fin.castAdd (multiDim d m) k) (fun i=>Fin.natAdd d (multiOrbital d m i k)) j

def multiOrbitalLabel (d:ℕ):(m:ℕ)→Fin m→Fin (d+d)→Fin (multiDim d m+multiDim d m)
  | 0,j,_=>Fin.elim0 j
  | m+1,j,k=>Fin.cases (multiLabelLeft (e:=multiDim d m) k)
    (fun i=>multiLabelRight (d:=d) (multiOrbitalLabel d m i k)) j

theorem multiOrbitalLabel_left (d m:ℕ) (j:Fin m) (k:Fin d):
    multiOrbitalLabel d m j (Fin.castAdd d k)=Fin.castAdd (multiDim d m) (multiOrbital d m j k):=by
  induction m with
  | zero=>exact Fin.elim0 j
  | succ m ih=>
    refine Fin.cases ?_ ?_ j
    · simp [multiOrbitalLabel,multiOrbital,multiLabelLeft]
    · intro i
      simp only [multiOrbitalLabel,multiOrbital,Fin.cases_succ,ih,multiLabelRight,Fin.addCases_left]

theorem multiOrbitalLabel_right (d m:ℕ) (j:Fin m) (k:Fin d):
    multiOrbitalLabel d m j (Fin.natAdd d k)=Fin.natAdd (multiDim d m) (multiOrbital d m j k):=by
  induction m with
  | zero=>exact Fin.elim0 j
  | succ m ih=>
    refine Fin.cases ?_ ?_ j
    · simp only [multiOrbitalLabel,multiOrbital,Fin.cases_zero,multiLabelLeft,Fin.addCases_right]
    · intro i
      simp only [multiOrbitalLabel,multiOrbital,Fin.cases_succ,ih,multiLabelRight,Fin.addCases_right]

/-- Each weighted row label is literally the sum of actual Majorana
operators over the corresponding mode in each copy. -/
theorem multiRowLabel_actual {d:ℕ} (h:ℕ→ℝ) (m:ℕ) (k:Fin (d+d)):
    multiRowLabel h m k=∑ j:Fin m,(h j:ℂ) • majorana (multiDim d m) (multiOrbitalLabel d m j k):=by
  induction m generalizing h with
  | zero=>simp [multiRowLabel]
  | succ m ih=>
    rw [multiRowLabel,multiMixedLabel,ih,Fin.sum_univ_succ,multiRightLift_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [multiRightLift_smul,multiRightLift_majorana]
    rfl

theorem multiMomentProduct_list {d:ℕ} (h:ℕ→ℝ) (f:ℕ→Reused.Fk (Fin d)) (m:ℕ):
    multiMomentProduct h f m=majoranaDilationProductAll ((List.range m).map (fun j=>(h j,f j))):=by
  induction m generalizing h f with
  | zero=>rfl
  | succ m ih=>
    rw [multiMomentProduct,ih,List.range_succ_eq_map,List.map_cons,List.map_map,majoranaDilationProductAll]
    rfl

theorem multiRow_probability {d:ℕ} (h:ℕ→ℝ) (f:ℕ→Reused.Fk (Fin d)) (hf:∀ j,IsEvenFock (f j))
    (g:Reused.Fk (Fin d)) (hg:IsEvenFock g) (m:ℕ)
    (U:MajoranaOp (multiDim d (m+1))) (hU:star U*U=1) (hU':U*star U=1)
    (hrow:∀ k:Fin (d+d),star U*majorana (multiDim d (m+1)) (multiLabelLeft (e:=multiDim d m) k)*U=
      ∑ j:Fin (m+1),(h j:ℂ) • majorana (multiDim d (m+1)) (multiOrbitalLabel d (m+1) j k)):
    (multiOutputProbability (e:=multiDim d m) g (U (multiProduct f (m+1))):ℂ)=
      ((2:ℂ)^d)⁻¹*⟪majoranaMomentFock g,multiMomentProduct h f (m+1)⟫_ℂ:=by
  rw [multiOutputProbability_pullback g _ U hU hU']
  apply congrArg (fun z:ℂ=>((2:ℂ)^d)⁻¹*z)
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro S _
  have hW:(fun j:Fin (d+d)=>star U*majorana (multiDim d (m+1)) (multiLabelLeft (e:=multiDim d m) j)*U)=multiRowLabel h (m+1):=by
    funext k
    rw [hrow,multiRowLabel_actual]
  rw [hW]
  change star ⟪g,majoranaMonomial S g⟫_ℂ*⟪multiProduct f (m+1),multiWord (multiRowLabel h (m+1)) S (multiProduct f (m+1))⟫_ℂ=
    multiMomentProduct h f (m+1) S*star (majoranaMoment g S:ℂ)
  rw [←multiRow_moment h f hf (m+1) S,majoranaMoment_ofReal g hg,majoranaMomentC,star_mul,star_pow,
      show star Complex.I=-Complex.I from Complex.conj_I]
  have he:(-Complex.I)^(S.card/2)*Complex.I^(S.card/2)=1:=by rw [←mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow]
  calc
    _=((-Complex.I)^(S.card/2)*Complex.I^(S.card/2)) * (star ⟪g,majoranaMonomial S g⟫_ℂ*⟪multiProduct f (m+1),multiWord (multiRowLabel h (m+1)) S (multiProduct f (m+1))⟫_ℂ):=by rw [he,one_mul]
    _=_:=by ring

/-- Real mode mixing entails the corresponding creator and Majorana pullbacks.
Only the first row is needed; the other rows do not affect the marginal. -/
theorem multiRow_majorana_of_ann {d:ℕ} (h:ℕ→ℝ) (m:ℕ)
    (U:MajoranaOp (multiDim d (m+1)))
    (hAnn:∀ k:Fin d,star U*Reused.ann (Fin.castAdd (multiDim d m) k)*U=
      ∑ j:Fin (m+1),(h j:ℂ) • Reused.ann (multiOrbital d (m+1) j k))
    (k:Fin (d+d)):
    star U*majorana (multiDim d (m+1)) (multiLabelLeft (e:=multiDim d m) k)*U=
      ∑ j:Fin (m+1),(h j:ℂ) • majorana (multiDim d (m+1)) (multiOrbitalLabel d (m+1) j k):=by
  have hCre (k:Fin d):star U*Reused.cre (Fin.castAdd (multiDim d m) k)*U=
      ∑ j:Fin (m+1),(h j:ℂ) • Reused.cre (multiOrbital d (m+1) j k):=by
    have H:=congrArg star (hAnn k)
    simpa only [star_mul,star_star,Reused.star_ann,star_sum,star_smul,Complex.star_def,Complex.conj_ofReal,mul_assoc] using H
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp only [multiLabelLeft,Fin.addCases_left,multiOrbitalLabel_left,majorana_left,majoranaPlus,Reused.star_ann,
      mul_add,add_mul,hAnn,hCre,smul_add,Finset.sum_add_distrib]
  · intro i
    simp only [multiLabelLeft,Fin.addCases_right,multiOrbitalLabel_right,majorana_right,majoranaMinus,Reused.star_ann,
      mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hAnn,hCre,smul_sub,Finset.smul_sum,Finset.sum_sub_distrib,smul_smul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> rw [mul_comm]

theorem multiRow_probability_bound {d:ℕ} (h:ℕ→ℝ) (f:ℕ→Reused.Fk (Fin d))
    (hf:∀ j,IsEvenFock (f j)) (hfn:∀ j,‖f j‖=1)
    (g:Reused.Fk (Fin d)) (hg:IsEvenFock g) (hgn:‖g‖=1) (m:ℕ)
    (hn:∑ j:Fin (m+1),h j^2=1)
    (U:MajoranaOp (multiDim d (m+1))) (hU:star U*U=1) (hU':U*star U=1)
    (hAnn:∀ k:Fin d,star U*Reused.ann (Fin.castAdd (multiDim d m) k)*U=
      ∑ j:Fin (m+1),(h j:ℂ) • Reused.ann (multiOrbital d (m+1) j k)):
    let L:=(List.range (m+1)).map (fun j=>(h j,f j))
    (multiOutputProbability (e:=multiDim d m) g (U (multiProduct f (m+1))):ℂ)=
      ((2:ℂ)^d)⁻¹*⟪majoranaMomentFock g,majoranaDilationProduct L⟫_ℂ ∧
    multiOutputProbability (e:=multiDim d m) g (U (multiProduct f (m+1)))≤
      Real.sqrt ((L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod):=by
  dsimp only
  let L:List (MajoranaInput d):=(List.range (m+1)).map (fun j=>(h j,f j))
  have hL:L≠[]:=by simp [L]
  have hP:=multiRow_probability h f hf g hg m U hU hU' (multiRow_majorana_of_ann h m U hAnn)
  rw [multiMomentProduct_list,majoranaDilationProductAll_nonempty L hL] at hP
  refine ⟨hP,?_⟩
  have hs:(L.map (fun p=>p.1^2/2)).sum=1/2:=by
    unfold L
    rw [List.map_map,←List.sum_toFinset _ (List.nodup_range)]
    simp only [List.toFinset_range,Function.comp_apply]
    rw [←Finset.sum_div]
    have HH:∑ j∈Finset.range (m+1),h j^2=1:=by rwa [←Fin.sum_univ_eq_sum_range]
    rw [HH]
  have hv:∀ p∈L,p.1^2/2≤1/2 ∧ IsEvenFock p.2 ∧ ‖p.2‖=1:=by
    intro p hp
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hp
    refine ⟨?_,hf j,hfn j⟩
    rw [←hs]
    exact List.single_le_sum (fun a ha=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha; positivity) _
      (List.mem_map.mpr ⟨(h j,f j),hp,rfl⟩)
  have hh:=majoranaMany_overlap_bound_all g hg hgn L hv hs
  have hpos:0≤multiOutputProbability (e:=multiDim d m) g (U (multiProduct f (m+1))):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have H:=congrArg norm hP
  rw [norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos] at H
  exact H.trans_le hh

end YangEvenCuts
