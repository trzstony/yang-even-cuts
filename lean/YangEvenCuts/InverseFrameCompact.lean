import YangEvenCuts.InverseGraphNormalize
namespace YangEvenCuts
open Set
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

abbrev InverseRawFrame (n:ℕ):=Fin (2*n)→Form (2*n) 1

def inverseFrameSet (n:ℕ):Set (InverseRawFrame n):=
  {v|∀ i j,inner (v i) (v j)=if i=j then 1 else 0}

theorem inverseFrameSet_closed (n:ℕ):IsClosed (inverseFrameSet n):=by
  have he:(inverseFrameSet n)=⋂ i:Fin (2*n),⋂ j:Fin (2*n),{v:InverseRawFrame n|inner (v i) (v j)=if i=j then 1 else 0}:=by
    ext v; simp [inverseFrameSet]
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_eq
  · unfold inner
    apply continuous_finsetSum _
    intro I hI
    have h1:Continuous (fun v:InverseRawFrame n=>v i I):=(continuous_apply I).comp (continuous_apply i)
    have h2:Continuous (fun v:InverseRawFrame n=>v j I):=(continuous_apply I).comp (continuous_apply j)
    exact h1.star.mul h2
  · exact continuous_const

theorem inverseFrameSet_bound (v:InverseRawFrame n) (hv:v∈inverseFrameSet n) (i:Fin (2*n)) (I:DetIndex (2*n) 1):
    ‖v i I‖ ≤ 1:=by
  have H:=hv i i
  simp only [if_pos rfl,inner] at H
  have H':(∑ J:DetIndex (2*n) 1,‖v i J‖^2)=1:=by
    have HH:=congrArg Complex.re H
    rw [Complex.re_sum] at HH
    simpa only [Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re,if_true,Complex.one_re] using HH
  have Hsingle:‖v i I‖^2 ≤ 1:=by
    rw [←H']
    exact Finset.single_le_sum (fun J _=>sq_nonneg (‖v i J‖)) (Finset.mem_univ I)
  nlinarith [norm_nonneg (v i I)]

theorem inverseFrameSet_compact (n:ℕ):IsCompact (inverseFrameSet n):=by
  let C:Set (InverseRawFrame n):={v|∀ i I,v i I∈Metric.closedBall (0:ℂ) 1}
  have hc:IsCompact C:=isCompact_pi_infinite (fun _=>isCompact_pi_infinite (fun _=>isCompact_closedBall _ _))
  apply hc.of_isClosed_subset (inverseFrameSet_closed n)
  intro v hv
  change ∀ i I,v i I∈Metric.closedBall (0:ℂ) 1
  intro i I
  rw [Metric.mem_closedBall,dist_zero_right]
  exact inverseFrameSet_bound v hv i I

noncomputable def inverseRawFrameWord (v:InverseRawFrame n):List (Fin (2*n))→PlaneFock n
  | []=>fockDelta ∅
  | i::L=>∑ j:Fin (2*n),v i (singletonIndex j) • Reused.cre j (inverseRawFrameWord v L)

theorem inverseRawFrameWord_eq (e:Frame (2*n)) (L:List (Fin (2*n))):
    inverseRawFrameWord e.vec L=frameWord e L:=by
  induction L with
  | nil=>rfl
  | cons i L ih=>
    rw [inverseRawFrameWord,frameWord,frameAnn_star,LinearMap.sum_apply]
    simp only [ih,Reused.star_ann,LinearMap.smul_apply]

theorem inverseRawFrameWord_continuous (L:List (Fin (2*n))):
    Continuous (fun v:InverseRawFrame n=>inverseRawFrameWord v L):=by
  induction L with
  | nil=>exact continuous_const
  | cons i L ih=>
    change Continuous (fun v:InverseRawFrame n=>∑ j:Fin (2*n),v i (singletonIndex j) • Reused.cre j (inverseRawFrameWord v L))
    apply continuous_finsetSum _
    intro j hj
    exact ((continuous_apply (singletonIndex j)).comp (continuous_apply i)).smul ((Reused.cre j).continuous_of_finiteDimensional.comp ih)

end YangEvenCuts
