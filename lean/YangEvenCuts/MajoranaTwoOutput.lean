import YangEvenCuts.MajoranaMixedExpansion
import YangEvenCuts.MajoranaOutputProjection
import YangEvenCuts.MajoranaManyBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem majorana_three_moment_term (f x y:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hx:IsEvenFock x) (hy:IsEvenFock y)
    (S I J:Finset (Fin (d+d))) (hd:Disjoint I J) (hS:I∪J=S) :
    star ⟪f,majoranaMonomial S f⟫_ℂ * (⟪x,majoranaMonomial I x⟫_ℂ*⟪y,majoranaMonomial J y⟫_ℂ)=
      (majoranaMoment f S:ℂ)*(majoranaMoment x I:ℂ)*(majoranaMoment y J:ℂ) := by
  by_cases hi:Even I.card
  · by_cases hj:Even J.card
    · have he:S.card=I.card+J.card:=by rw [← hS,Finset.card_union_of_disjoint hd]
      have hpow:S.card/2=I.card/2+J.card/2:=by
        obtain ⟨a,ha⟩:=hi
        obtain ⟨b,hb⟩:=hj
        omega
      nth_rw 1 [← Complex.conj_ofReal (majoranaMoment f S)]
      change _=star (majoranaMoment f S:ℂ)*(majoranaMoment x I:ℂ)*(majoranaMoment y J:ℂ)
      rw [majoranaMoment_ofReal f hf,majoranaMoment_ofReal x hx,majoranaMoment_ofReal y hy,
        majoranaMomentC,majoranaMomentC,majoranaMomentC,star_mul,star_pow,
        show star Complex.I=-Complex.I from Complex.conj_I]
      have hp:(-Complex.I)^(S.card/2)*(Complex.I^(I.card/2)*Complex.I^(J.card/2))=1:=by
        rw [← pow_add,← hpow,← mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow]
      calc
        _ = 1*(star ⟪f,majoranaMonomial S f⟫_ℂ*(⟪x,majoranaMonomial I x⟫_ℂ*⟪y,majoranaMonomial J y⟫_ℂ)):=by rw [one_mul]
        _ = _:=by rw [← hp]; ring
    · rw [majorana_odd_moment_zero y hy J (Nat.not_even_iff_odd.mp hj),majoranaMoment_ofReal y hy,
        majoranaMomentC,majorana_odd_moment_zero y hy J (Nat.not_even_iff_odd.mp hj)]
      ring
  · rw [majorana_odd_moment_zero x hx I (Nat.not_even_iff_odd.mp hi),majoranaMoment_ofReal x hx,
      majoranaMomentC,majorana_odd_moment_zero x hx I (Nat.not_even_iff_odd.mp hi)]
    ring

theorem wedgeFock_powerset (x y:Reused.Fk (Fin (d+d))) (S:Finset (Fin (d+d))) :
    wedgeFock x y S=∑ I∈S.powerset,shuffleSign I (S\I)*x I*y (S\I) := by
  rw [wedgeFock_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun I=>I⊆S)]
  have he:(∑ I∈Finset.univ.filter (fun I=>¬I⊆S),∑ J:Finset (Fin (d+d)),wedgeKernel I J S*x I*y J)=0:=by
    apply Finset.sum_eq_zero
    intro I hI
    have hn:¬I⊆S:=(Finset.mem_filter.mp hI).2
    apply Finset.sum_eq_zero
    intro J _
    unfold wedgeKernel
    rw [if_neg]
    · ring
    · intro h
      exact hn (by rw [← h.2]; exact Finset.subset_union_left)
  rw [he,add_zero,show Finset.univ.filter (fun I:Finset (Fin (d+d))=>I⊆S)=S.powerset by ext I; simp]
  apply Finset.sum_congr rfl
  intro I hI
  have hs:=Finset.mem_powerset.mp hI
  rw [Finset.sum_eq_single (S\I)]
  · unfold wedgeKernel
    rw [if_pos ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hs⟩]
  · intro J _ hJ
    unfold wedgeKernel
    rw [if_neg]
    · ring
    · intro h
      apply hJ
      ext j
      simp only [Finset.mem_sdiff]
      have hh: j∈S ↔ j∈I∨j∈J:=by rw [← h.2,Finset.mem_union]
      have hdd:¬(j∈I∧j∈J):=by intro hmem; exact Finset.disjoint_left.mp h.1 hmem.1 hmem.2
      tauto
  · simp

theorem majoranaTwoOutput_term (f x y:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hx:IsEvenFock x) (hy:IsEvenFock y)
    (a b:ℝ) (S:Finset (Fin (d+d))) :
    star ⟪f,majoranaMonomial S f⟫_ℂ *
        ⟪blockTensor x y,majoranaMixedWord (a:ℂ) (b:ℂ) (S.sort (·≤·)) (blockTensor x y)⟫_ℂ=
      (majoranaMoment f S:ℂ)*wedgeFock
        (fockD (fun _=>a) (majoranaMomentFock x)) (fockD (fun _=>b) (majoranaMomentFock y)) S := by
  rw [majoranaMixedWord_action _ _ _ _ hx,wedgeFock_powerset,inner_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hs:=Finset.mem_powerset.mp hI
  let J:=S\I
  change star ⟪f,majoranaMonomial S f⟫_ℂ*⟪blockTensor x y,mixedActionTerm (a:ℂ) (b:ℂ) x y I J⟫_ℂ=_
  unfold mixedActionTerm
  rw [inner_smul_right,blockTensor_inner',fockD_apply,fockD_apply,fockWeight_const,fockWeight_const]
  change _=(majoranaMoment f S:ℂ)*(shuffleSign I J*((a:ℂ)^I.card*(majoranaMoment x I:ℂ))*((b:ℂ)^J.card*(majoranaMoment y J:ℂ)))
  rw [show star ⟪f,majoranaMonomial S f⟫_ℂ*(shuffleSign I J*(a:ℂ)^I.card*(b:ℂ)^J.card*(⟪x,majoranaMonomial I x⟫_ℂ*⟪y,majoranaMonomial J y⟫_ℂ))=
      (shuffleSign I J*(a:ℂ)^I.card*(b:ℂ)^J.card)*(star ⟪f,majoranaMonomial S f⟫_ℂ*(⟪x,majoranaMonomial I x⟫_ℂ*⟪y,majoranaMonomial J y⟫_ℂ)) by ring,
    majorana_three_moment_term f x y hf hx hy S I J Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hs)]
  ring

theorem majoranaTwoOutput_probability (f x y:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hx:IsEvenFock x) (hy:IsEvenFock y) (θ:ℝ) :
    (firstOutputProbability f (majoranaRotation d θ (blockTensor x y)):ℂ)=
      ((2:ℂ)^d)⁻¹ * ⟪majoranaMomentFock f,wedgeFock
          (fockD (fun _=>Real.cos θ) (majoranaMomentFock x)) (fockD (fun _=>Real.sin θ) (majoranaMomentFock y))⟫_ℂ := by
  rw [firstOutputProbability_rotation,PiLp.inner_apply]
  apply congrArg (fun t:ℂ=>((2:ℂ)^d)⁻¹*t)
  apply Finset.sum_congr rfl
  intro S _
  rw [majoranaTwoOutput_term f x y hf hx hy]
  simp only [RCLike.inner_apply]
  change _=_ * star (majoranaMoment f S:ℂ)
  rw [show star (majoranaMoment f S:ℂ)=(majoranaMoment f S:ℂ) from Complex.conj_ofReal _]
  ring

theorem majoranaTwoOutput_bound (f x y:Reused.Fk (Fin d)) (hf:IsEvenFock f) (hx:IsEvenFock x) (hy:IsEvenFock y)
    (hn:‖f‖=1) (θ:ℝ) (hc:Real.cos θ≠0) (hs:Real.sin θ≠0) :
    firstOutputProbability f (majoranaRotation d θ (blockTensor x y))≤
      Real.sqrt (majoranaRotationReturn x (2*Real.arcsin (|Real.cos θ|/Real.sqrt 2))*
        majoranaRotationReturn y (2*Real.arcsin (|Real.sin θ|/Real.sqrt 2))) := by
  let L:List (MajoranaInput d):=[(Real.cos θ,x),(Real.sin θ,y)]
  have hv:∀ p∈L,0<p.1^2/2 ∧ p.1^2/2≤1/2 ∧ IsEvenFock p.2:=by
    intro p hp
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨by positivity,by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)],hx⟩
    · exact ⟨by positivity,by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)],hy⟩
  have hsum:(L.map (fun p=>p.1^2/2)).sum=1/2:=by
    simp [L]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hh:=majoranaMany_overlap_bound f hf hn L (by simp [L]) hv hsum
  have he:=majoranaTwoOutput_probability f x y hf hx hy θ
  have hp:0≤firstOutputProbability f (majoranaRotation d θ (blockTensor x y)):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hh': ‖(firstOutputProbability f (majoranaRotation d θ (blockTensor x y)):ℂ)‖=
      ((2:ℝ)^d)⁻¹*‖⟪majoranaMomentFock f,majoranaDilationProduct L⟫_ℂ‖:=by
    rw [he,norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
    rfl
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hh'
  rw [hh']
  simpa only [L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using hh

end
end YangEvenCuts
