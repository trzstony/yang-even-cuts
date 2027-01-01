import YangEvenCuts.SubsetFramePair
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000

theorem subsetPolar_select {ι:Type*} [DecidableEq ι] (s:Finset ι) (g e:ι→ℝ)
    (hg:∀ i∈s,0≤g i) (hMass:3/4≤∑ i∈s,g i) (ε:ℝ) (hε:0≤ε)
    (hsum:∑ i∈s,g i*e i≤ε):
    ∃ i∈s,0<g i ∧ e i≤(4/3)*ε:=by
  by_contra! H
  let T:=s.filter (fun i=>0<g i)
  have hT:∑ i∈T,g i=∑ i∈s,g i:=by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with h
    · rfl
    · have hh:=le_antisymm (le_of_not_gt h) (hg i hi)
      simp [hh]
  have hn:T.Nonempty:=by
    by_contra! he
    have hh: T=∅:=he
    rw [hh,Finset.sum_empty] at hT
    linarith
  have hTs:∑ i∈T,g i*e i=∑ i∈s,g i*e i:=by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with h
    · rfl
    · have hh:=le_antisymm (le_of_not_gt h) (hg i hi)
      simp [hh]
  have HL:(∑ i∈T,g i*((4/3)*ε))<∑ i∈T,g i*e i:=by
    apply Finset.sum_lt_sum_of_nonempty hn
    intro i hi
    have h:=Finset.mem_filter.mp hi
    exact mul_lt_mul_of_pos_left (H i h.1 h.2) h.2
  rw [←Finset.sum_mul,hT,hTs] at HL
  have hh:=mul_le_mul_of_nonneg_right hMass (show 0≤(4/3)*ε by positivity)
  nlinarith only [HL,hh,hsum]

theorem subsetPolar_selected_distance {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x q:E) (ζ:ℂ) (hζ:‖ζ‖=1) (hq:‖q‖=1) (hx:‖x‖≤1) (a ε:ℝ)
    (ha:0≤a) (hε:0≤ε) (h:1-‖x‖^2+‖x-(ζ*(a:ℂ)) • q‖^2≤ε):
    |a-1|≤Real.sqrt ε+ε ∧ ‖x-ζ • q‖≤2*Real.sqrt ε+ε:=by
  have hn:0≤1-‖x‖^2:=by nlinarith [norm_nonneg x]
  have h1:‖x-(ζ*(a:ℂ)) • q‖≤Real.sqrt ε:=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hε]
    linarith
  have h2:1-‖x‖≤ε:=by
    have hh:‖x‖^2≤‖x‖:=by rw [pow_two]; exact mul_le_of_le_one_right (norm_nonneg _) hx
    nlinarith [sq_nonneg ‖x-(ζ*(a:ℂ)) • q‖]
  have hnq:‖(ζ*(a:ℂ)) • q‖=a:=by rw [norm_smul,norm_mul,hζ,hq,mul_one,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hd:=abs_norm_sub_norm_le x ((ζ*(a:ℂ)) • q)
  rw [hnq] at hd
  have h3:|a-1|≤Real.sqrt ε+ε:=by
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  refine ⟨h3,?_⟩
  have hdiff:‖(ζ*(a:ℂ)) • q-ζ • q‖=|a-1|:=by
    rw [←sub_smul,show ζ*(a:ℂ)-ζ=ζ*((a:ℂ)-1) by ring,norm_smul,norm_mul,hζ,hq,one_mul,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  calc
    _=‖(x-(ζ*(a:ℂ)) • q)+((ζ*(a:ℂ)) • q-ζ • q)‖:=by abel
    _≤_:= (norm_add_le _ _).trans (by rw [hdiff]; linarith)

end YangEvenCuts
