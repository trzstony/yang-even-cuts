import YangEvenCuts.RigidityQuadraticReference
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem rigidityQuadratic_13 (n c a b:ℕ) (hn:n=c+a+b+2) (hn6:6≤n)
    (hc0:0<c) (hca:a+1≤c) (hab:a≤b)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (htsum:∑ i,t i=1)
    (x z:PlaneFock n) (hx:sectorGradeSupport (a+1) x)
    (hoff:∀ I:Finset (Fin n),x (pairCoords I)=0)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (t i))) a) (gradeEmbed u)) x=0)
    (d:ℝ) (hd: d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) t))
    (hdsmall:d≤1/8) (hcδ:4*(c:ℝ)*d≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2)
    (hsmall:32*Real.exp 2*((a+c:ℕ):ℝ)^2*d^2≤ε)
    (hL:∀ i h:Fin n,i≠h→
      sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>subsetQ t c (pairCoords I))≤
        rigidityFlatAvoid n c*(1+(8*Real.exp 1*(c:ℝ)*d+68*Real.exp 2*(c:ℝ)^2*d^2))):
    let α:=8*Real.exp 1*(c:ℝ)*d+68*Real.exp 2*(c:ℝ)^2*d^2
    let K:=max (((1+α)*(stringB (n-2) a c+ε))/(1-ε)^2) ((3/4:ℝ)*(1+α))
    ‖fullVolume (subsetQ t c) x z‖^2≤yang c (a+1) (b+1)*rigidityPairCost c a b*K*(‖x‖^2*‖z‖^2):=by
  let α:=8*Real.exp 1*(c:ℝ)*d+68*Real.exp 2*(c:ℝ)^2*d^2
  let K:=max (((1+α)*(stringB (n-2) a c+ε))/(1-ε)^2) ((3/4:ℝ)*(1+α))
  let C:=yang c (a+1) (b+1)*rigidityPairCost c a b*K
  let L:=rigidityFlatAvoid n c*(1+α)
  have hd0:0≤d:=by rw [hd]; exact Real.sqrt_nonneg _
  have hα:0≤α:=by unfold α; positivity
  have hL0:0≤L:=by
    unfold L rigidityFlatAvoid
    have H:((c+2:ℕ):ℝ)≤n:=by exact_mod_cast (show c+2≤n by omega)
    push_cast at H
    positivity [show 0≤(n:ℝ)-c by linarith,show 0≤(n:ℝ)-c-1 by linarith,show 0≤(n:ℝ)-1 by linarith [Nat.cast_nonneg (α:=ℝ) c]]
  have hK:0≤K:=(by positivity:0≤(3/4:ℝ)*(1+α)).trans (le_max_right _ _)
  have hC:0≤C:=by unfold C rigidityPairCost; positivity [yang_pos c (a+1) (b+1)]
  have H1:=stringDeflate_endpoint n a c b (by omega) hn6 t ht htsum (rigidityIndex 1 x)
    (rigidityIndex_grade _ _ _ hx) (rigidityIndex_singles _ _) (rigidityIndex_tangent _ _ _ x htan)
    (by omega) d hd hdsmall hcδ ε hε hε1 hsmall
  have h1:‖wedgeFock (subsetQ t c) (rigidityIndex 1 x)‖^2≤C*‖rigidityIndex 1 x‖^2:=by
    dsimp only at H1
    change _≤C*_
    refine H1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have HH:=mul_le_mul_of_nonneg_left (le_max_left ((1+α)*(stringB (n-2) a c+ε)/(1-ε)^2) ((3/4:ℝ)*(1+α))) (show 0≤yang c (a+1) (b+1)*rigidityPairCost c a b by unfold rigidityPairCost; positivity [yang_pos c (a+1) (b+1)])
    convert HH using 1
    unfold α rigidityPairCost
    ring
  have HC:(3/4:ℝ)*yang c ((a+1)-1) ((b+1)-1)*L≤C:=by
    simp only [Nat.add_sub_cancel]
    unfold L C
    rw [show (3/4:ℝ)*yang c a b*(rigidityFlatAvoid n c*(1+α))=(yang c a b*rigidityFlatAvoid n c)*((3/4:ℝ)*(1+α)) by ring,rigidityFlat_cost_product n c a b hn]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by unfold rigidityPairCost; positivity [yang_pos c (a+1) (b+1)])
  have H:=rigidityQuadratic_wedge_improved c (a+1) (b+1) (by omega) hc0 hca (by omega) (subsetQ t c) x (stringLocalQ_paired_support _ c) hx hoff L C hL0 hC hL h1 HC
  have HH:=pow_le_pow_left₀ (norm_nonneg _) (fullVolume_pair_bound (subsetQ t c) x z) 2
  rw [mul_pow] at HH
  exact HH.trans ((mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (by unfold C; ring))

end YangEvenCuts
