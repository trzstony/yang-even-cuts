import YangEvenCuts.RigidityComparableReferences
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_omit_uniform (j:ℕ) (hn:6≤n) (hj:j≤n-2)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1) (he:0<subsetElem Finset.univ w j)
    (d:ℝ) (hd:d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) w)) (hdsmall:d≤1/8)
    (hjδ:4*(j:ℝ)*d≤1) (hsmall:2*Real.exp 2*(j:ℝ)^2*d^2≤1/2):
    ∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) j (fun I=>subsetQ w j (pairCoords I))≤
      rigidityFlatAvoid n j*(1+(8*Real.exp 1*(j:ℝ)*d+68*Real.exp 2*(j:ℝ)^2*d^2)):=by
  have hd0:0≤d:=by rw [hd]; positivity
  have hd2:d^2=subsetDeviation Finset.univ (1/(n:ℝ)) w:=by rw [hd,Real.sq_sqrt (show 0≤subsetDeviation Finset.univ (1/(n:ℝ)) w from Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  intro i h hne
  apply rigidityReference_Q_avoid w hw j he i h hne _ (by positivity)
  have H:=subset_omission_ratio (Finset.univ:Finset (Fin n)) w i h (Finset.mem_univ _) (Finset.mem_univ _) hne
    (by simpa using hn) hws (fun i _=>hw i) j (by simpa using hj)
  simp only [Finset.card_univ,Fintype.card_fin] at H
  rw [hd]
  exact (H (hd ▸ hdsmall) (hd ▸ hjδ) (hd2 ▸ hsmall))

theorem rigidity_inclusion_uniform (j:ℕ) (hn:4≤n) (hj:1≤j) (hjn:j≤n)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1)
    (he:subsetFlat n j/2≤subsetElem Finset.univ w j)
    (d:ℝ) (hd:d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) w)):
    ∀ i:Fin n,subsetInclusion Finset.univ w j {i}≤(j:ℝ)/n+2*Real.exp 3*(j:ℝ)*d:=by
  have H:=subsetInclusion_deviation_bound (Finset.univ:Finset (Fin n)) w j (by simpa using hn) hj (by simpa using hjn) (fun i _=>hw i) hws
    (by simpa only [Finset.card_univ,Fintype.card_fin,subsetFlat] using he)
  simp only [Finset.card_univ,Fintype.card_fin] at H
  have hd2:d^2=subsetDeviation Finset.univ (1/(n:ℝ)) w:=by rw [hd,Real.sq_sqrt (show 0≤subsetDeviation Finset.univ (1/(n:ℝ)) w from Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  have hd0:0≤d:=by rw [hd]; positivity
  intro i
  have H1:(subsetInclusion Finset.univ w j {i}-(j:ℝ)/n)^2≤
      subsetDeviation Finset.univ ((j:ℝ)/n) (fun i=>subsetInclusion Finset.univ w j {i}):=
    Finset.single_le_sum (f:=fun k=> (subsetInclusion Finset.univ w j {k}-(j:ℝ)/n)^2) (fun k hk=>sq_nonneg _) (Finset.mem_univ i)
  rw [←hd2] at H
  have H2:subsetInclusion Finset.univ w j {i}-(j:ℝ)/n≤2*Real.exp 3*(j:ℝ)*d:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow]
    exact (H1.trans H).trans_eq (by ring)
  linarith

theorem rigidityPairCost_eq_A_sq (c a b:ℕ):rigidityPairCost c a b=(rigidityA ((a:ℝ)+1) ((b:ℝ)+1) c)^2:=by
  rw [←rigidityPairCost_eq_A,Real.sq_sqrt (by unfold rigidityPairCost; positivity)]

theorem rigidityComparable_endpoint (r s t:ℕ) (hn:n=r+s+t) (hn6:6≤n) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1)
    (her:0<subsetElem Finset.univ w r) (hes:0<subsetElem Finset.univ w s)
    (hem:subsetFlat n (r+s)/2≤subsetElem Finset.univ w (r+s))
    (d:ℝ) (hd:d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) w)) (hdsmall:d≤1/8)
    (hsδ:4*(s:ℝ)*d≤1) (hsmall:2*Real.exp 2*(s:ℝ)^2*d^2≤1/2)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2) (hsmall2:32*Real.exp 2*((r-1+s:ℕ):ℝ)^2*d^2≤ε)
    (x y z:PlaneFock n) (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport t z)
    (hx1:‖x‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) (rigidityOff x)=0)
    (δ γ e₀ ρ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (hrel:δ*(s:ℝ)≤r)
    (hγ:0≤γ) (hγ1:γ<1) (he₀:0≤e₀) (hρ:1≤ρ) (hρ2:ρ≤2)
    (ξ1 ξ2 ξ3:ℂ) (hξ1:‖ξ1‖=1) (hξ2:‖ξ2‖=1) (hξ3:‖ξ3‖=1)
    (hclose1:‖rigidityPaired x-ξ1 • subsetQ w r‖≤e₀)
    (hclose2:‖rigidityPaired y-ξ2 • subsetQ w s‖≤e₀)
    (hclose3:‖rigidityPaired z-ξ3 • rigidityDual (subsetQ w (r+s))‖≤e₀)
    (hmax:‖fullVolume x y z‖=ρ*Real.sqrt (yang r s t))
    (hρmax:maxVolume (2*n) (2*r) (2*s) (2*t)=ρ*Real.sqrt (yang r s t))
    (hK:let α:=8*Real.exp 1*(s:ℝ)*d+68*Real.exp 2*(s:ℝ)^2*d^2
      max (((1+α)*(stringB (n-2) (r-1) s+ε))/(1-ε)^2) ((3/4:ℝ)*(1+α))≤γ^2)
    (hsmall3:let β:=(1-γ)*δ/16
      let αr:=8*Real.exp 1*(r:ℝ)*d+68*Real.exp 2*(r:ℝ)^2*d^2
      let η:=2*Real.exp 3*((r+s:ℕ):ℝ)*d
      ‖rigidityOff x‖≤β/32∧‖rigidityOff y‖≤β/32∧‖rigidityOff z‖≤β/32∧
      Real.sqrt (1/((n:ℝ)-1)+2*η+η^2)+Real.sqrt αr+2*e₀≤β/16):
    rigidityOff x=0∧rigidityOff y=0∧rigidityOff z=0:=by
  let αr:=8*Real.exp 1*(r:ℝ)*d+68*Real.exp 2*(r:ℝ)^2*d^2
  let η:=2*Real.exp 3*((r+s:ℕ):ℝ)*d
  have hd0:0≤d:=by rw [hd]; positivity
  have hαr:0≤αr:=by unfold αr; positivity
  have hη:0≤η:=by unfold η; positivity
  have hN: (2:ℝ)≤n:=by exact_mod_cast (show 2≤n by omega)
  have hη':0≤1/((n:ℝ)-1)+2*η+η^2:=by positivity [show 0≤(n:ℝ)-1 by linarith]
  have hEm:0<subsetElem Finset.univ w (r+s):=lt_of_lt_of_le (by unfold subsetFlat; positivity [Nat.choose_pos (show r+s≤n by omega)]) hem
  have hR1:=rigiditySubsetQ_paired w r
  have hR2:=rigiditySubsetQ_paired w s
  have hR3:=rigidityDual_paired (subsetQ w (r+s)) t (r+s) (by omega) (rigiditySubsetQ_paired w (r+s))
  have hE1:=rigidityOff_support r x hx
  have hE2:=rigidityOff_support s y hy
  have hE3:=rigidityOff_support t z hz
  have hRcast:(r:ℝ)≤(s:ℝ):=by exact_mod_cast hrs
  have hrδ:4*(r:ℝ)*d≤1:=by nlinarith only [mul_le_mul_of_nonneg_right hRcast hd0,hsδ]
  have hrsmall:2*Real.exp 2*(r:ℝ)^2*d^2≤1/2:=by
    have H:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) r) hRcast 2) (show 0≤2*Real.exp 2*d^2 by positivity)
    nlinarith only [H,hsmall]
  have HL1:=rigidity_omit_uniform r hn6 (by omega) w hw hws her d hd hdsmall hrδ hrsmall
  have HL2:=rigidity_omit_uniform s hn6 (by omega) w hw hws hes d hd hdsmall hsδ hsmall
  have Hinc:=rigidity_inclusion_uniform (r+s) (by omega) (by omega) (by omega) w hw hws hem d hd
  obtain ⟨p,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have H12:=rigidityQuadratic_volume_dual n (p+1+(q+1)) (b+1) p q (by omega) (by omega) w hw hEm
    (rigidityOff x) (rigidityOff y) hE1 (rigidityOff_paired_zero x) η hη Hinc
  have H23:=rigidityQuadratic_volume_Q n (p+1) q b (by omega) w hw her (rigidityOff y) (rigidityOff z) hE2 (rigidityOff_paired_zero y) αr hαr HL1
  have H13:=rigidityQuadratic_13 n (q+1) p b (by omega) hn6 (by omega) (by omega) (by omega) w hw hws
    (rigidityOff x) (rigidityOff z) hE1 (rigidityOff_paired_zero x) (by simpa using htan) d hd hdsmall hsδ ε hε hε1 (by simpa using hsmall2) HL2
  dsimp only at H13
  rw [rigidityPairCost_eq_A_sq] at H12 H23 H13
  push_cast at H12 H23 H13
  have H13':‖fullVolume (subsetQ w (q+1)) (rigidityOff x) (rigidityOff z)‖^2≤
      yang (q+1) (p+1) (b+1)*(γ*rigidityA ((p:ℝ)+1) ((b:ℝ)+1) ((q:ℝ)+1))^2*(‖rigidityOff x‖^2*‖rigidityOff z‖^2):=by
    refine H13.trans ?_
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show max (((1+(8*Real.exp 1*((q:ℝ)+1)*d+68*Real.exp 2*((q:ℝ)+1)^2*d^2))*(stringB (n-2) p (q+1)+ε))/(1-ε)^2) ((3/4:ℝ)*(1+(8*Real.exp 1*((q:ℝ)+1)*d+68*Real.exp 2*((q:ℝ)+1)^2*d^2)))≤γ^2 by simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using hK) (show 0≤yang (q+1) (p+1) (b+1)*rigidityA (p+1) (b+1) (q+1)^2 by positivity [yang_pos (q+1) (p+1) (b+1)])) (show 0≤‖rigidityOff x‖^2*‖rigidityOff z‖^2 by positivity)
    convert HH using 1 <;> push_cast <;> ring
  apply rigidityComparable_from_references (p+1) (q+1) (b+1) hn hr hrs hst δ γ e₀ (1/((n:ℝ)-1)+2*η+η^2) αr ρ hδ hδ1 hrel hγ hγ1 he₀ hη' hαr hρ hρ2
    x y z (subsetQ w (p+1)) (subsetQ w (q+1)) (rigidityDual (subsetQ w (p+1+(q+1)))) hx hy hz
    (sectorPairedSupport_grade _ _ hR1) (sectorPairedSupport_grade _ _ hR2) (sectorPairedSupport_grade _ _ hR3) hx1 hy1 hz1
    ξ1 ξ2 ξ3 hξ1 hξ2 hξ3 hclose1 hclose2 hclose3 hsmall3 hmax hρmax
  · exact_mod_cast H12
  · exact H23.trans_eq (by push_cast; ring)
  · exact_mod_cast H13'

end YangEvenCuts
