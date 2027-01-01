import YangEvenCuts.WickOddClosure

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d a:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1500000
theorem v3_wickPrev_adjoint_bound (b:ℝ) (A:ℕ→ℝ) {k L:ℕ} (hk:k≤L)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) k)
    (hprev:∀ a≤L,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤A a*‖gradeEmbed w‖) :
    ‖star (wickFock b (gradeEmbed v)) ξ‖≤A k*‖gradeEmbed v‖ := by
  obtain ⟨w,hw⟩:=wickSharp_grade v
  rw [←wickSharp_map,hw]
  have h:=hprev k hk w
  have hn:‖gradeEmbed w‖=‖gradeEmbed v‖:=by rw [←hw,wickSharp_norm]
  rw [hn] at h
  exact h

theorem v3_wickPrev_product_expect (b:ℝ) (A:ℕ→ℝ) {k l L:ℕ} (hk:k≤L) (hl:l≤L)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) k) (u:Form (d+d) l)
    (hprev:∀ a≤L,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤A a*‖gradeEmbed w‖)
    (hA:∀ k,0≤A k) :
    ‖wickExpectation ξ (wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u))‖≤
    A k*A l*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  apply (wickExpectation_product ξ _ _).trans
  calc
    _ ≤ (A k*‖gradeEmbed v‖)*(A l*‖gradeEmbed u‖) := by
      exact mul_le_mul (v3_wickPrev_adjoint_bound b A hk ξ v hprev) (hprev l hl u) (norm_nonneg _) (mul_nonneg (hA k) (norm_nonneg _))
    _ = _:=by ring


theorem v3_wickInverseTerm_expect_bound (b:ℝ) (A:ℕ→ℝ) {a L:ℕ} (hA:∀ k,0≤A k)
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a) (K:Finset (WickLabel d))
    (hK:K.card≤a) (hk:a-K.card≤L)
    (hprev:∀ k≤L,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤A k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K)‖≤
      (A (a-K.card))^2*(‖wickClosedWeight (-1) b a K‖*
        ‖wickLeftResidual K (gradeEmbed v)‖*‖wickRightResidual K (gradeEmbed u)‖) := by
  obtain ⟨x,hx⟩:=wickOrderedAnn_grade K v hK
  obtain ⟨y,hy⟩:=wickPartner_grade K u hK
  have hx':wickLeftResidual K (gradeEmbed v)=gradeEmbed x:=hx
  have hy':wickRightResidual K (gradeEmbed u)=gradeEmbed y:=hy
  unfold wickInverseTerm
  rw [hx',hy',map_smul,smul_eq_mul,norm_mul]
  calc
    _ ≤ ‖wickClosedWeight (-1) b a K‖*(A (a-K.card)*A (a-K.card)*‖gradeEmbed x‖*‖gradeEmbed y‖):=
      mul_le_mul_of_nonneg_left (v3_wickPrev_product_expect b A hk hk ξ x y hprev hA) (norm_nonneg _)
    _ = _:=by ring


theorem v3_wickInverse_expect_group_bound (b:ℝ) (A:ℕ→ℝ) (hA:∀ k,0≤A k)
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤A k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K)‖≤
      ∑ h∈Finset.Icc 1 a,(A (a-h))^2*wickLossCost (-1) b a h (gradeEmbed v) (gradeEmbed u) := by
  rw [wickInverseTerm_group,map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  have hmem:=Finset.mem_Icc.mp hh
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  rw [wickLossCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K _
  have hk:K.val.card≤a:=by rw [K.property]; exact hmem.2
  have hlt:a-K.val.card≤a-1:=by rw [K.property]; omega
  have H:=v3_wickInverseTerm_expect_bound b A hA ξ v u K.val hk hlt
    (fun k hk=>hprev k (by omega))
  rw [K.property] at H
  exact H

theorem v3_wickOddOneInverse_expect_bound (b:ℝ) (A:ℕ→ℝ) (hA:∀ k,0≤A k)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a) (ha:Odd a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤A k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickOddOneInverse b a (gradeEmbed v))‖≤
      ∑ h∈Finset.Icc 1 (a-1),(A (a-1-h))^2*wickOddOneCost b a h (gradeEmbed v) := by
  unfold wickOddOneInverse
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  have hterm (t:WickLabel d) :
    ‖wickExpectation ξ (∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),
      wickInverseTerm b (a-1) (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v)) K)‖≤
      ∑ h∈Finset.Icc 1 (a-1),(A (a-1-h))^2*
        wickLossCost (-1) b (a-1) h (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v)) := by
    obtain ⟨k,hk⟩:=ha
    obtain ⟨x,hx⟩:=wickAnn_grade_pred v (by omega) t
    obtain ⟨y,hy⟩:=wickSharp_grade x
    rw [hx,hy]
    exact v3_wickInverse_expect_group_bound b A hA ξ y x (fun k hk'=>hprev k (by omega))
  calc
    _ ≤ ∑ t:WickLabel d,∑ h∈Finset.Icc 1 (a-1),(A (a-1-h))^2*
        wickLossCost (-1) b (a-1) h (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v)) := by
      apply Finset.sum_le_sum
      intro t _
      exact hterm t
    _ = _:=by rw [Finset.sum_comm]; simp_rw [←Finset.mul_sum,wickOddOneCost]


theorem v3_wickDoubleTerm_expect_bound (b:ℝ) (A:ℕ→ℝ) (hA:∀ k,0≤A k) {L:ℕ}
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a) (I K:Finset (WickLabel d))
    (hIK:I.card+K.card≤a) (hk:a-(I.card+K.card)≤L)
    (hprev:∀ k≤L,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤A k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)‖≤
      (A (a-(I.card+K.card)))^2*(‖wickClosedWeight 1 b a I*wickClosedWeight (-1) b (a-I.card) K‖*
      ‖wickLeftResidual K (wickLeftResidual I (gradeEmbed v))‖*‖wickRightResidual K (wickRightResidual I (gradeEmbed u))‖) := by
  have hx:=wickDoubleLeft_grade v I K hIK
  have hy:=wickDoubleRight_grade u I K hIK
  unfold wickDoubleTerm
  rw [←hx,←hy,map_smul,smul_eq_mul,norm_mul]
  calc
    _ ≤ ‖wickClosedWeight 1 b a I*wickClosedWeight (-1) b (a-I.card) K‖*
      (A (a-(I.card+K.card))*A (a-(I.card+K.card))*
        ‖gradeEmbed (wickDoubleLeftCoeff v I K)‖*‖gradeEmbed (wickDoubleRightCoeff u I K)‖):=
      mul_le_mul_of_nonneg_left (v3_wickPrev_product_expect b A hk hk ξ _ _ hprev hA) (norm_nonneg _)
    _ = _:=by ring

theorem v3_wickDoubleHigh_expect_bound (b:ℝ) (A:ℕ→ℝ) (hA:∀ k,0≤A k)
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤A k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),∑ K:Finset (WickLabel d),
      wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)‖≤
      ∑ h∈Finset.Icc 1 a,(A (a-h))^2*(∑ l∈(Finset.Icc 1 h).filter (fun l=>2≤l),
        wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u)) := by
  rw [wickDoubleTerm_high_sum,map_sum]
  apply (norm_sum_le _ _).trans
  have hh:Finset.Icc 1 (min a a)=Finset.Icc 1 a:=by rw [min_self]
  rw [Fintype.sum_sigma,←hh,←Finset.sum_coe_sort (Finset.Icc 1 (min a a))]
  apply Finset.sum_le_sum
  intro h hh
  have hmem:=Finset.mem_Icc.mp h.property
  rw [Fintype.sum_sigma,Finset.mul_sum,Finset.sum_filter,←Finset.sum_coe_sort (Finset.Icc 1 h.val)]
  apply Finset.sum_le_sum
  intro l _
  have hl:=Finset.mem_Icc.mp l.property
  by_cases hl2:2≤l.val
  · rw [ite_eq_left hl2,wickDoubleCost_eq,Finset.mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro I _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K _
    have hIK:I.val.card+K.val.card=h.val:=by rw [I.property,K.property]; omega
    have hx:2≤(wickLossIndex_pair (show WickLossIndex d a a from ⟨h,l,I,K⟩)).1.card:=by change 2≤I.val.card; rw [I.property]; exact hl2
    rw [ite_eq_left hx]
    have H:=v3_wickDoubleTerm_expect_bound b A hA ξ v u I.val K.val (by omega : I.val.card+K.val.card≤a)
      (L:=a-1) (by omega) (fun k hk=>hprev k (by omega))
    rw [hIK] at H
    exact H
  · rw [ite_eq_right hl2]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro p _
    have hx:¬2≤(wickLossIndex_pair (show WickLossIndex d a a from ⟨h,l,p⟩)).1.card:=by change ¬2≤p.1.val.card; rw [p.1.property]; exact hl2
    rw [ite_eq_right hx,map_zero,norm_zero]


theorem v3_wickOddOne_sum_shift (b:ℝ) (A:ℕ→ℝ) (v:Form (d+d) a) :
    (∑ h∈Finset.Icc 1 (a-1),(A (a-1-h))^2*wickOddOneCost b a h (gradeEmbed v))=
      ∑ h∈Finset.Icc 2 a,(A (a-h))^2*wickOddOneCost b a (h-1) (gradeEmbed v) := by
  apply Finset.sum_bij (fun i _=>i+1)
  · intro i hi
    have hh:=Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi j hj he
    omega
  · intro j hj
    have h:=Finset.mem_Icc.mp hj
    exact ⟨j-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i hi
    have h₁:a-1-i=a-(i+1):=by omega
    rw [h₁, Nat.add_sub_cancel]

theorem v3_wickOddHigh_sum_shift (b:ℝ) (A:ℕ→ℝ) (v u:Form (d+d) a) :
    (∑ h∈Finset.Icc 1 a,(A (a-h))^2*(∑ l∈(Finset.Icc 1 h).filter (fun l=>2≤l),
        wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u))) =
    ∑ h∈Finset.Icc 2 a,(A (a-h))^2*(∑ l∈(Finset.range (h+1)).filter (fun l=>2≤l),
        wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u)) := by
  have he (h:ℕ):(Finset.Icc 1 h).filter (fun l=>2≤l)=(Finset.range (h+1)).filter (fun l=>2≤l):=by
    ext l
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
    omega
  simp_rw [he]
  have hs:Finset.Icc 2 a ⊆ Finset.Icc 1 a:=by
    intro x hx; have hh:=Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩
  symm
  apply Finset.sum_subset hs
  intro h hh hn
  have h1:h=1:=by
    have hm:=Finset.mem_Icc.mp hh
    rw [Finset.mem_Icc] at hn
    omega
  subst h
  have hz:(Finset.range (1+1)).filter (fun l:ℕ=>2≤l)=∅:=by
    ext l; simp
  rw [hz,Finset.sum_empty,mul_zero]

theorem v3_wickOddError_expect_bound (b:ℝ) (A:ℕ→ℝ) (hA:∀ k,0≤A k)
    (ξ:Reused.Fk (Fin d)) (v w:Form (d+d) a) (ha:Odd a)
    (hprev:∀ k<a,∀ u:Form (d+d) k,‖wickFock b (gradeEmbed u) ξ‖≤A k*‖gradeEmbed u‖) :
    ‖wickExpectation ξ (wickOddOneInverse b a (gradeEmbed v)+wickOddHigh b v w)‖≤
    ∑ h∈Finset.Icc 2 a,(A (a-h))^2*wickOddErrorCost b a h (gradeEmbed v) (gradeEmbed w) := by
  have h₁:=v3_wickOddOneInverse_expect_bound b A hA ξ v ha hprev
  rw [v3_wickOddOne_sum_shift] at h₁
  have h₂:=v3_wickDoubleHigh_expect_bound b A hA ξ w v hprev
  have h₃:=v3_wickDoubleHigh_expect_bound b A hA ξ v w hprev
  rw [v3_wickOddHigh_sum_shift] at h₂ h₃
  unfold wickOddHigh
  simp only [map_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃))).trans
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  unfold wickOddErrorCost
  ring_nf
  rfl


/-- Odd recurrence for any degree-wise bounds, applied on the original input.
No degree shift of the input and no q-dependent loss is needed. -/
theorem v3_wickOdd_recurrence (b:ℝ) (A:ℕ→ℝ) (hA:∀ k,0≤A k)
    (hb:0≤b) (hb':b≤1) {J:ℕ} (ha:a≤2*J) (ho:Odd a)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a)
    (hprev:∀ k<a,∀ u:Form (d+d) k,‖wickFock b (gradeEmbed u) ξ‖≤A k*‖gradeEmbed u‖) :
    ‖wickFock b (gradeEmbed v) ξ‖^2+‖star (wickFock b (gradeEmbed v)) ξ‖^2≤
      ((a:ℝ)*(A (a-1))^2+∑ h∈Finset.Icc 2 a,2*(8*(J:ℝ))^h*(A (a-h))^2)*‖gradeEmbed v‖^2 := by
  obtain ⟨w,hw'⟩:=wickSharp_grade v
  have hw:=hw'.symm
  have hpos:0<a:=by obtain ⟨k,hk⟩:=ho; omega
  have e:=wick_odd_anticommutator b v w ho hw
  have er:=congrArg (fun U:WickOp d=>(wickExpectation ξ U).re) e
  simp only [map_add,Complex.add_re,map_sum,Complex.re_sum,wickExpectation_star_self,wickExpectation_self_star] at er
  have herr:=v3_wickOddError_expect_bound b A hA ξ v w ho hprev
  have hcost: (∑ h∈Finset.Icc 2 a,(A (a-h))^2*wickOddErrorCost b a h (gradeEmbed v) (gradeEmbed w)) ≤
      (∑ h∈Finset.Icc 2 a,2*(8*(J:ℝ))^h*(A (a-h))^2)*‖gradeEmbed v‖^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro h hh
    calc
      _ ≤ (A (a-h))^2*(2*(8*(J:ℝ))^h*‖gradeEmbed v‖^2) :=
        mul_le_mul_of_nonneg_left (wickOddErrorCost_cap b hb hb' v w ho ha (Finset.mem_Icc.mp hh).1 hw) (sq_nonneg _)
      _ = _ := by ring
  have hre:=Complex.re_le_norm (wickExpectation ξ (wickOddOneInverse b a (gradeEmbed v)+wickOddHigh b v w))
  rw [map_add,Complex.add_re] at hre
  rw [map_add] at herr
  have hsum : (∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed v)) ξ‖^2) ≤
      (a:ℝ)*(A (a-1))^2*‖gradeEmbed v‖^2 := by
    calc
      _ ≤ ∑ t:WickLabel d,(A (a-1))^2*‖Reused.ann t (gradeEmbed v)‖^2 := by
        apply Finset.sum_le_sum
        intro t _
        obtain ⟨u,hu⟩:=wickAnn_grade_pred v hpos t
        rw [hu,←mul_pow]
        gcongr
        exact hprev _ (by omega) u
      _ = _ := by rw [←Finset.mul_sum,wickAnn_sum_sq v hpos]; ring
  calc
    _ ≤ _ := er.le
    _ ≤ _ := add_le_add hsum (hre.trans (herr.trans hcost))
    _ = _ := by ring
end
end YangEvenCuts
