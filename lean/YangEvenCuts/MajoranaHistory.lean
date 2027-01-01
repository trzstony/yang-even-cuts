import YangEvenCuts.MajoranaOutputMoments
import YangEvenCuts.PhysicalCreationWedge

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem majorana_moment_overlap_parity (x y:Reused.Fk (Fin d)) (n m:ℕ)
    (hx:HasFockParity x n) (hy:HasFockParity y m) :
    (‖⟪x,y⟫_ℂ‖^2:ℂ)=((2:ℂ)^d)⁻¹*⟪majoranaMomentFock x,majoranaMomentFock y⟫_ℂ := by
  rw [majoranaProjector_overlap,PiLp.inner_apply]
  apply congrArg (fun z:ℂ=>((2:ℂ)^d)⁻¹*z)
  apply Finset.sum_congr rfl
  intro S _
  simp only [RCLike.inner_apply]
  change star ⟪x,majoranaMonomial S x⟫_ℂ*⟪y,majoranaMonomial S y⟫_ℂ=
    (majoranaMoment y S:ℂ)*star (majoranaMoment x S:ℂ)
  rw [HasFockParity.moment_ofReal _ _ hx,HasFockParity.moment_ofReal _ _ hy,majoranaMomentC,majoranaMomentC,star_mul,star_pow,
    show star Complex.I=-Complex.I from Complex.conj_I]
  have hp:(-Complex.I)^(S.card/2)*Complex.I^(S.card/2)=1:=by rw [← mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow]
  calc
    _ = 1*(star ⟪x,majoranaMonomial S x⟫_ℂ*⟪y,majoranaMonomial S y⟫_ℂ):=by rw [one_mul]
    _ = _:=by rw [← hp]; ring

/-- Each history records the occupation basis of every discarded output. -/
def MixHistory (d:ℕ) : ℕ→Type
  | 0=>Unit
  | m+1=>MixHistory d m × Finset (Fin d)

instance mixHistoryFintype (d m:ℕ) : Fintype (MixHistory d m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih =>
    letI:=ih
    exact inferInstanceAs (Fintype (MixHistory d m × Finset (Fin d)))

noncomputable def historyInput (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) : (m:ℕ)→MixHistory d m→Reused.Fk (Fin d)
  | 0,_=>f 0
  | m+1,h=>firstOutputSlice (majoranaRotation d (θ m) (blockTensor (historyInput f θ m h.1) (f (m+1)))) h.2

def historyParity (d:ℕ) : (m:ℕ)→MixHistory d m→ℕ
  | 0,_=>0
  | m+1,h=>historyParity d m h.1+h.2.card

theorem historyInput_parity (f:ℕ→Reused.Fk (Fin d)) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ) (m:ℕ) (h:MixHistory d m) :
    HasFockParity (historyInput f θ m h) (historyParity d m h) := by
  induction m with
  | zero => exact HasFockParity.even _ (hf _)
  | succ m ih =>
    change HasFockParity (firstOutputSlice (majoranaRotation d (θ m) (blockTensor (historyInput f θ m h.1) (f (m+1)))) h.2) (historyParity d m h.1+h.2.card)
    have hh:=blockTensor_parity _ _ _ _ (ih h.1) (HasFockParity.even (f (m+1)) (hf (m+1)))
    rw [add_zero] at hh
    exact firstOutputSlice_parity _ _ (majoranaRotation_preserves_parity _ _ _ hh) h.2

noncomputable def historyMoment (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) : Reused.Fk (Fin (d+d)) :=
  ∑ h:MixHistory d m,majoranaMomentFock (historyInput f θ m h)

theorem historyMoment_zero (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) :
    historyMoment f θ 0=majoranaMomentFock (f 0) := by
  unfold historyMoment
  change (∑ h:Unit,majoranaMomentFock (f 0))=_
  simp

theorem historyMoment_succ (f:ℕ→Reused.Fk (Fin d)) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ) (m:ℕ) :
    historyMoment f θ (m+1)=wedgeFock (fockD (fun _=>Real.cos (θ m)) (historyMoment f θ m))
      (fockD (fun _=>Real.sin (θ m)) (majoranaMomentFock (f (m+1)))) := by
  unfold historyMoment
  change (∑ h:MixHistory d m × Finset (Fin d),majoranaMomentFock
    (firstOutputSlice (majoranaRotation d (θ m) (blockTensor (historyInput f θ m h.1) (f (m+1)))) h.2))=_
  rw [Fintype.sum_prod_type,map_sum,wedgeFock_sum_left]
  apply Finset.sum_congr rfl
  intro h _
  exact majoranaOutputMomentVector _ _ _ _ (historyInput_parity f hf θ m h) (HasFockParity.even (f (m+1)) (hf (m+1))) (θ m)

noncomputable def historyProbability (g:Reused.Fk (Fin d)) (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) : ℝ :=
  ∑ h:MixHistory d m,‖⟪g,historyInput f θ m h⟫_ℂ‖^2

theorem historyProbability_moment (g:Reused.Fk (Fin d)) (f:ℕ→Reused.Fk (Fin d)) (hg:IsEvenFock g) (hf:∀ k,IsEvenFock (f k)) (θ:ℕ→ℝ) (m:ℕ) :
    (historyProbability g f θ m:ℂ)=((2:ℂ)^d)⁻¹*⟪majoranaMomentFock g,historyMoment f θ m⟫_ℂ := by
  unfold historyProbability historyMoment
  push_cast
  rw [inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  exact majorana_moment_overlap_parity _ _ _ _ (HasFockParity.even g hg) (historyInput_parity f hf θ m h)

end
end YangEvenCuts
