import YangEvenCuts.WickOddOneExpect
import YangEvenCuts.WickOddHighExpect

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a J:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickOddOne_sum_shift (b B:ℝ) (v:Form (d+d) a) :
    (∑ h∈Finset.Icc 1 (a-1),(wickT B J (a-1-h))^2*wickOddOneCost b a h (gradeEmbed v))=
      ∑ h∈Finset.Icc 2 a,(wickT B J (a-h))^2*wickOddOneCost b a (h-1) (gradeEmbed v) := by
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

theorem wickOddHigh_sum_shift (b B:ℝ) (v u:Form (d+d) a) :
    (∑ h∈Finset.Icc 1 a,(wickT B J (a-h))^2*(∑ l∈(Finset.Icc 1 h).filter (fun l=>2≤l),
        wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u))) =
    ∑ h∈Finset.Icc 2 a,(wickT B J (a-h))^2*(∑ l∈(Finset.range (h+1)).filter (fun l=>2≤l),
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

theorem wickOddError_expect_bound (b B:ℝ) (hB:0<B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (v w:Form (d+d) a) (ha:Odd a)
    (hprev:∀ k<a,∀ u:Form (d+d) k,‖wickFock b (gradeEmbed u) ξ‖≤wickT B J k*‖gradeEmbed u‖) :
    ‖wickExpectation ξ (wickOddOneInverse b a (gradeEmbed v)+wickOddHigh b v w)‖≤
    ∑ h∈Finset.Icc 2 a,(wickT B J (a-h))^2*wickOddErrorCost b a h (gradeEmbed v) (gradeEmbed w) := by
  have h₁:=wickOddOneInverse_expect_bound b B hB hJ ξ v ha hprev
  rw [wickOddOne_sum_shift] at h₁
  have h₂:=wickDoubleHigh_expect_bound b B hB hJ ξ w v hprev
  have h₃:=wickDoubleHigh_expect_bound b B hB hJ ξ v w hprev
  rw [wickOddHigh_sum_shift] at h₂ h₃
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

end
end YangEvenCuts
