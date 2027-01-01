import YangEvenCuts.MajoranaPowerJensen

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem historyRow_nonzero (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (hc:∀ k,Real.cos (θ k)≠0) (hs:∀ k,Real.sin (θ k)≠0) (m:ℕ) :
    ∀p∈historyRow f θ m,p.1≠0 := by
  induction m with
  | zero => intro p hp; simp [historyRow] at hp; subst p; norm_num
  | succ m ih =>
    intro p hp
    simp only [historyRow,List.mem_append,List.mem_map,List.mem_singleton] at hp
    rcases hp with ⟨q,hq,rfl⟩|rfl
    · exact mul_ne_zero (hc _) (ih q hq)
    · exact hs _

noncomputable def historyReturnProduct (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) : ℝ :=
    ((historyRow f θ m).map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod

theorem historyProbability_bound (g:Reused.Fk (Fin d)) (f:ℕ→Reused.Fk (Fin d))
    (hg:IsEvenFock g) (hgn:‖g‖=1) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ)
    (hc:∀ k,Real.cos (θ k)≠0) (hs:∀ k,Real.sin (θ k)≠0) (m:ℕ) :
    historyProbability g f θ m≤Real.sqrt (historyReturnProduct f θ m) := by
  let L:=historyRow f θ m
  have hv:∀ p∈L,0<p.1^2/2 ∧ p.1^2/2≤1/2 ∧ IsEvenFock p.2:=by
    intro p hp
    have hne:=historyRow_nonzero f θ hc hs m p hp
    refine ⟨by positivity,?_,historyRow_even f hf θ m p hp⟩
    rw [← historyRow_sum f θ m]
    exact List.single_le_sum (fun a ha=>by
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha
      positivity) _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hh:=majoranaMany_overlap_bound g hg hgn L (historyRow_nonempty f θ m) hv (historyRow_sum f θ m)
  have he:=historyProbability_row g f hg hf θ m
  have hp:0≤historyProbability g f θ m:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hh': ‖(historyProbability g f θ m:ℂ)‖=
      ((2:ℝ)^d)⁻¹*‖⟪majoranaMomentFock g,majoranaDilationProduct L⟫_ℂ‖:=by
    rw [he,norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hh'
  rw [hh']
  exact hh

theorem historyRow_constant (y:Reused.Fk (Fin d)) (θ:ℝ) (m:ℕ) :
    historyRow (fun _=>y) (fun _=>θ) m=(Real.cos θ^m,y)::
      ((List.range m).reverse.map (fun j=>(Real.sin θ*Real.cos θ^j,y))) := by
  induction m with
  | zero => simp [historyRow]
  | succ m ih =>
    rw [historyRow,ih,List.map_cons,List.map_map,List.cons_append]
    congr 1
    · simp [scaleMajoranaInput,pow_succ']
    · rw [List.range_succ_eq_map,List.reverse_cons,List.map_append]
      congr 1
      · rw [← List.map_reverse,List.map_map]
        congr 1
        funext j
        simp only [Function.comp_apply,scaleMajoranaInput,pow_succ',Prod.mk.injEq,true_and]
        constructor <;> first | trivial | ring
      · simp

theorem historyReturnProduct_constant (y:Reused.Fk (Fin d)) (θ:ℝ) (m:ℕ) :
    historyReturnProduct (fun _=>y) (fun _=>θ) m=
      majoranaRotationReturn y (2*Real.arcsin (|Real.cos θ^m|/Real.sqrt 2))*
        ∏ j∈Finset.range m,majoranaRotationReturn y (2*Real.arcsin (|Real.sin θ*Real.cos θ^j|/Real.sqrt 2)) := by
  unfold historyReturnProduct
  rw [historyRow_constant,List.map_cons,List.prod_cons,List.map_map]
  congr 1
  rw [List.map_reverse,List.prod_reverse]
  rw [← List.toFinset_range, List.prod_toFinset _ (List.nodup_range)]
  rfl

theorem majorana_repeated_compression (y:Reused.Fk (Fin d)) (hy:IsEvenFock y) (hn:‖y‖=1)
    (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/4) (m:ℕ) (hm:Even m) :
    majoranaRotationReturn y θ^(4*m)≤
      ∏ j∈Finset.range m,majoranaRotationReturn y (2*Real.arcsin (Real.sin θ*Real.cos θ^j/Real.sqrt 2)) := by
  let A:=majoranaCompression y θ
  have hj:=symmetric_power_jensen A (majoranaCompression_symmetric y hy θ) y hn m hm
  change (⟪y,majoranaCompression y θ y⟫_ℂ).re^m ≤ _ at hj
  rw [majoranaCompression_return] at hj
  have hU:0<majoranaRotationReturn y θ:=majoranaRotationReturn_pos y hy hn θ hθ.le (by linarith [Real.pi_pos])
  have hpow:majoranaRotationReturn y θ^m≤‖⟪y,(A^m) y⟫_ℂ‖:=hj.trans (Complex.re_le_norm _)
  have hp:=historyCompressed_probability y (fun _=>y) (fun _=>hn) (fun _=>θ) m
  rw [historyCompressed_const] at hp
  have hcos:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hsin:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hnprob:=historyProbability_bound y (fun _=>y) hy hn (fun _=>hy) (fun _=>θ) (fun _=>hcos.ne') (fun _=>hsin.ne') m
  have hle:(majoranaRotationReturn y θ^m)^2 ≤Real.sqrt (historyReturnProduct (fun _=>y) (fun _=>θ) m):=
    (pow_le_pow_left₀ (pow_nonneg hU.le _) hpow 2).trans (hp.trans hnprob)
  have hprod:0≤historyReturnProduct (fun _=>y) (fun _=>θ) m:=by
    unfold historyReturnProduct
    apply List.prod_nonneg
    intro a ha
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
    have hne:=historyRow_nonzero (fun _=>y) (fun _=>θ) (fun _=>hcos.ne') (fun _=>hsin.ne') m p hp
    have hb:p.1^2/2≤1/2:=by
      rw [← historyRow_sum (fun _=>y) (fun _=>θ) m]
      exact List.single_le_sum (fun a ha=>by
        obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha
        positivity) _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hr:=halfFraction_angle_range p.1 hb
    exact (majoranaRotationReturn_pos p.2 (historyRow_even _ (fun _=>hy) _ m p hp) (historyRow_unit _ (fun _=>hn) _ m p hp) _ hr.1 hr.2).le
  have hh:=pow_le_pow_left₀ (sq_nonneg _) hle 2
  rw [Real.sq_sqrt hprod,← pow_mul,← pow_mul,show m*(2*2)=4*m by omega,historyReturnProduct_constant] at hh
  have hprod2:0≤∏ j∈Finset.range m,majoranaRotationReturn y (2*Real.arcsin (|Real.sin θ*Real.cos θ^j|/Real.sqrt 2)):=by
    apply Finset.prod_nonneg
    intro j hj
    have he:(Real.sin θ*Real.cos θ^j)^2/2≤1/2:=by
      have h1:0≤Real.cos θ^j:=pow_nonneg hcos.le _
      have h2:Real.cos θ^j≤1:=pow_le_one₀ hcos.le (Real.cos_le_one _)
      have h3:0≤Real.sin θ*Real.cos θ^j:=mul_nonneg hsin.le h1
      have h4:Real.sin θ*Real.cos θ^j≤1:=by
        calc
          _ ≤ Real.sin θ*1:=mul_le_mul_of_nonneg_left h2 hsin.le
          _ ≤ 1:=by simpa using Real.sin_le_one θ
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h4)]
    have hr:=halfFraction_angle_range _ he
    exact (majoranaRotationReturn_pos _ hy hn _ hr.1 hr.2).le
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right (majoranaRotationReturn_le_one y hn _) hprod2).trans
  rw [one_mul]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro j _
  rw [abs_of_nonneg (mul_nonneg hsin.le (pow_nonneg hcos.le _))]

end
end YangEvenCuts
