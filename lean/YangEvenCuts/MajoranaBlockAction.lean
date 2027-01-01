import YangEvenCuts.MajoranaDoubled

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
variable (i:Fin d) (x y:Reused.Fk (Fin d))

theorem blockTensor_ann_left :
    Reused.ann (Fin.castAdd d i) (blockTensor x y)=blockTensor (Reused.ann i x) y := by
  ext U
  rw [← blockUnion_split U,Reused.ann_apply]
  simp only [blockUnion_mem_left,blockTensor_apply,Reused.ann_apply]
  by_cases h:i∈blockLeft U
  · simp [h]
  · rw [if_neg h,if_neg h,blockUnion_insert_left,sg_block_left,blockTensor_apply]
    ring

theorem blockTensor_cre_left :
    Reused.cre (Fin.castAdd d i) (blockTensor x y)=blockTensor (Reused.cre i x) y := by
  ext U
  rw [← blockUnion_split U,Reused.cre_apply]
  simp only [blockUnion_mem_left,blockTensor_apply,Reused.cre_apply]
  by_cases h:i∈blockLeft U
  · rw [if_pos h,if_pos h,blockUnion_erase_left,sg_block_left,blockTensor_apply]
    ring
  · simp [h]

theorem blockTensor_ann_right :
    Reused.ann (Fin.natAdd d i) (blockTensor x y)=blockTensor (fockParity d x) (Reused.ann i y) := by
  ext U
  rw [← blockUnion_split U,Reused.ann_apply]
  simp only [blockUnion_mem_right,blockTensor_apply,Reused.ann_apply,
    fockParity,fockD_apply,fockWeight_const,show ((-1:ℝ):ℂ)=-1 by norm_num]
  by_cases h:i∈blockRight U
  · simp [h]
  · rw [if_neg h,if_neg h,blockUnion_insert_right,sg_block_right,blockTensor_apply]
    ring

theorem blockTensor_cre_right :
    Reused.cre (Fin.natAdd d i) (blockTensor x y)=blockTensor (fockParity d x) (Reused.cre i y) := by
  ext U
  rw [← blockUnion_split U,Reused.cre_apply]
  simp only [blockUnion_mem_right,blockTensor_apply,Reused.cre_apply,
    fockParity,fockD_apply,fockWeight_const,show ((-1:ℝ):ℂ)=-1 by norm_num]
  by_cases h:i∈blockRight U
  · rw [if_pos h,if_pos h,blockUnion_erase_right,sg_block_right,blockTensor_apply]
    ring
  · simp [h]

theorem blockTensor_majorana_left (j:Fin (d+d)) :
    majorana (d+d) (doubledLabelLeft j) (blockTensor x y)=blockTensor (majorana d j x) y := by
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [doubledLabelLeft,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,LinearMap.add_apply,
      blockTensor_ann_left,blockTensor_cre_left]
    ext U
    rw [← blockUnion_split U]
    simp only [PiLp.add_apply,blockTensor_apply]
    ring
  · intro k
    simp only [doubledLabelLeft,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,
      LinearMap.smul_apply,LinearMap.sub_apply,blockTensor_ann_left,blockTensor_cre_left]
    ext U
    rw [← blockUnion_split U]
    simp only [PiLp.smul_apply,PiLp.sub_apply,blockTensor_apply,smul_eq_mul]
    ring

theorem blockTensor_majorana_right (j:Fin (d+d)) :
    majorana (d+d) (doubledLabelRight j) (blockTensor x y)=blockTensor (fockParity d x) (majorana d j y) := by
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [doubledLabelRight,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,LinearMap.add_apply,
      blockTensor_ann_right,blockTensor_cre_right]
    ext U
    rw [← blockUnion_split U]
    simp only [PiLp.add_apply,blockTensor_apply]
    ring
  · intro k
    simp only [doubledLabelRight,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,
      LinearMap.smul_apply,LinearMap.sub_apply,blockTensor_ann_right,blockTensor_cre_right]
    ext U
    rw [← blockUnion_split U]
    simp only [PiLp.smul_apply,PiLp.sub_apply,blockTensor_apply,smul_eq_mul]
    ring

theorem blockTensor_majoranaD (j:Fin (d+d)) :
    majoranaD j (blockTensor x y)=blockTensor (majorana d j (fockParity d x)) (majorana d j y) := by
  rw [majoranaD,mul_apply_eq_comp,blockTensor_majorana_right,blockTensor_majorana_left]

noncomputable def majoranaDWord (L:List (Fin (d+d))) : MajoranaOp (d+d) :=
  (L.map majoranaD).prod

theorem blockTensor_smul_left' (a:ℂ) :
    blockTensor (a • x) y=a • blockTensor x y := by
  ext U
  rw [← blockUnion_split U,blockTensor_apply,PiLp.smul_apply,PiLp.smul_apply,blockTensor_apply]
  simp only [smul_eq_mul]
  ring

theorem blockTensor_inner' (u v:Reused.Fk (Fin d)) :
    ⟪blockTensor x y,blockTensor u v⟫_ℂ=⟪x,u⟫_ℂ*⟪y,v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  calc
    _ = ∑ P:Finset (Fin d)×Finset (Fin d),
        star (x P.1*y P.2)*(u P.1*v P.2) :=
      Fintype.sum_equiv (blockSetEquiv d d) _ _ (fun S=>by
        change (u (blockLeft S)*v (blockRight S))*star (x (blockLeft S)*y (blockRight S))=
          star (x (blockLeft S)*y (blockRight S))*(u (blockLeft S)*v (blockRight S))
        ring)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      simp only [RCLike.inner_apply,star_mul,Complex.star_def]
      ring

theorem majoranaDWord_action (L:List (Fin (d+d))) :
    majoranaDWord L (blockTensor x y)=
      (-1:ℂ)^(reversalExponent L.length) •
        blockTensor (majoranaWord L (((fockParity d)^L.length) x)) (majoranaWord L y) := by
  induction L with
  | nil => simp [majoranaDWord,reversalExponent]
  | cons j L ih =>
    rw [show majoranaDWord (j::L)=majoranaD j*majoranaDWord L from rfl,
      mul_apply_eq_comp,ih,map_smul,blockTensor_majoranaD]
    have hh:=congrArg (fun A:MajoranaOp d=>A (((fockParity d)^L.length) x)) (fockParity_word L)
    simp only [mul_apply_eq_comp,LinearMap.smul_apply] at hh
    rw [hh,map_smul,blockTensor_smul_left',smul_smul,← pow_add,List.length_cons,reversalExponent,
      majoranaWord_cons,mul_apply_eq_comp,mul_apply_eq_comp,pow_succ']
    rw [add_comm (reversalExponent L.length)]
    rfl

theorem majoranaDProduct_word (S:Finset (Fin (d+d))) :
    commutingProduct majoranaD majoranaD_commute S = majoranaDWord (S.sort (·≤·)) := by
  unfold commutingProduct majoranaDWord
  have h:=Finset.noncommProd_toFinset (S.sort (·≤·)) majoranaD
    (fun i _ j _ _=>majoranaD_commute i j) (Finset.sort_nodup _ _)
  simpa only [Finset.sort_toFinset] using h

theorem majoranaDProduct_moment (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (S:Finset (Fin (d+d))) :
    ⟪blockTensor f f,commutingProduct majoranaD majoranaD_commute S (blockTensor f f)⟫_ℂ=
      (majoranaMoment f S:ℂ)^2 := by
  have hpow:∀ n:ℕ,((fockParity d)^n) f=f:=by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,fockParity_even f hf]
  rw [majoranaDProduct_word,majoranaDWord_action,Finset.length_sort,hpow,inner_smul_right,
    blockTensor_inner']
  change (-1:ℂ)^(reversalExponent S.card)*(⟪f,majoranaMonomial S f⟫_ℂ*⟪f,majoranaMonomial S f⟫_ℂ)=_
  rw [majoranaMoment_ofReal f hf,majoranaMomentC]
  by_cases he:Even S.card
  · obtain ⟨n,hn⟩:=he
    rw [show S.card=2*n by omega,reversalExponent_even_sign,show 2*n/2=n by omega,mul_pow,← pow_mul,mul_comm n 2,pow_mul,show Complex.I^2=(-1:ℂ) by rw [pow_two,Complex.I_mul_I]]
    ring
  · rw [majorana_odd_moment_zero f hf S (Nat.not_even_iff_odd.mp he)]
    ring

end
end YangEvenCuts
