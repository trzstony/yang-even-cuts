import YangEvenCuts.InverseProductEnergy
import YangEvenCuts.InverseProductPhase
import YangEvenCuts.InverseProductPositiveD
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseTopProbability (z:ℝ):ℝ:=z^2/(1+z^2)

theorem inverseTopProbability_bounds (z:ℝ):0 ≤ inverseTopProbability z ∧ inverseTopProbability z≤1:=by
  unfold inverseTopProbability
  exact ⟨by positivity,(div_le_one (by positivity)).2 (by linarith)⟩

theorem inverseTopProbability_sqrt (z:ℝ) (hz:0≤z):
    Real.sqrt (inverseTopProbability z)=z/Real.sqrt (1+z^2) ∧
    Real.sqrt (1-inverseTopProbability z)=1/Real.sqrt (1+z^2):=by
  unfold inverseTopProbability
  rw [Real.sqrt_div (sq_nonneg z),Real.sqrt_sq hz]
  refine ⟨rfl,?_⟩
  rw [show 1-z^2/(1+z^2)=1/(1+z^2) by field_simp; ring,Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]

theorem inverseTopBasis_column (z:ℝ) (hz:0≤z) (k:Fin 4):
    inverseLocalBasis z k 0=
      if k=0 then (Real.sqrt (1-inverseTopProbability z):ℂ) else
      if k=1 then (Real.sqrt (inverseTopProbability z):ℂ) else 0:=by
  obtain ⟨h0,h1⟩:=inverseTopProbability_sqrt z hz
  fin_cases k <;> simp [inverseLocalBasis,h0,h1]

theorem inverseProductEquiv_pair (I:Finset (Fin n)) (i:Fin n):
    inverseProductEquiv n (pairCoords I) i=if i∈I then 1 else 0:=by
  apply inverseLocalSet_bijective.injective
  rw [inverseProductEquiv_apply,inverseOcc_pair]
  split_ifs <;> rfl

theorem inverseProductEquiv_paired_iff (S:Finset (Fin (2*n))):
    (∃ I:Finset (Fin n),pairCoords I=S) ↔ ∀ i:Fin n,inverseProductEquiv n S i=0 ∨ inverseProductEquiv n S i=1:=by
  constructor
  · rintro ⟨I,rfl⟩ i
    rw [inverseProductEquiv_pair]
    split_ifs <;> simp
  · intro h
    let I:=Finset.univ.filter (fun i:Fin n=>inverseProductEquiv n S i=1)
    refine ⟨I,?_⟩
    apply (inverseProductEquiv n).injective
    funext i
    rw [inverseProductEquiv_pair]
    rcases h i with he|he
    · rw [he]
      simp [I,he]
    · rw [he]
      simp [I,he]

theorem inverseTopBasis_tensor (z:Fin n→ℝ) (hz:∀ i,0≤z i):
    Matrix.toEuclideanLin (inverseTensorMatrix (fun i=>inverseLocalBasis (z i))) (inverseProductDelta (fun _ :Fin n=> (0:Fin 4)))=
      inverseProductCoord (inversePairedProduct (fun i=>inverseTopProbability (z i))):=by
  ext k
  obtain ⟨S,rfl⟩:=(inverseProductEquiv n).surjective k
  rw [inverseProductCoord_apply,Matrix.toLpLin_apply]
  change (∑ t:Fin n→Fin 4,(∏ i:Fin n,inverseLocalBasis (z i) (inverseProductEquiv n S i) (t i))*(if t=(fun _=>0) then 1 else 0))=_
  rw [Finset.sum_eq_single (fun _=>0)]
  · rw [ite_eq_left rfl,mul_one]
    simp_rw [inverseTopBasis_column _ (hz _)]
    by_cases h:∃ I:Finset (Fin n),pairCoords I=S
    · obtain ⟨I,rfl⟩:=h
      rw [inversePairedProduct_at]
      simp_rw [inverseProductEquiv_pair]
      have he: (∏ i:Fin n,if (if i∈I then (1:Fin 4) else 0)=0 then (Real.sqrt (1-inverseTopProbability (z i)):ℂ)
           else if (if i∈I then (1:Fin 4) else 0)=1 then (Real.sqrt (inverseTopProbability (z i)):ℂ) else 0)=
           ∏ i:Fin n,if i∈I then (Real.sqrt (inverseTopProbability (z i)):ℂ) else (Real.sqrt (1-inverseTopProbability (z i)):ℂ):=by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases he:i∈I <;> simp [he]
      rw [he,Finset.prod_ite]
      unfold inversePairedCoeff
      push_cast
      congr 1 <;> apply Finset.prod_congr <;> try (ext i; simp) <;> try (intros; rfl)
      all_goals intros; rfl
    · rw [inversePairedProduct_zero _ S (fun I hI=>h ⟨I,hI⟩)]
      have H:∃ i:Fin n,inverseProductEquiv n S i≠0 ∧ inverseProductEquiv n S i≠1:=by
        by_contra! H
        apply h
        apply (inverseProductEquiv_paired_iff S).2
        intro i
        by_cases he:inverseProductEquiv n S i=0
        · exact Or.inl he
        · exact Or.inr (H i he)
      obtain ⟨i,hi,hj⟩:=H
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi,ite_eq_right hj])
  · intro t ht hne
    rw [ite_eq_right hne,mul_zero]
  · simp

theorem inverseProductCoord_sub (x y:PlaneFock n):
    inverseProductCoord (x-y)=inverseProductCoord x-inverseProductCoord y:=by rfl

theorem inverseProductCoord_smul (ζ:ℂ) (x:PlaneFock n):
    inverseProductCoord (ζ • x)=ζ • inverseProductCoord x:=by rfl

noncomputable def inverseProductZ (a b c p:ℝ):ℝ:=
  inverseLocalZ (inverseLocalS (inverseLocalAlpha a b c) p)
    (inverseLocalT (inverseLocalBeta a b c) p)
    (inverseLocalJ (inverseLocalAlpha a b c) (inverseLocalBeta a b c) p)

theorem inverseProduct_top_recovery (a b c:ℝ) (p:Fin n→ℝ) (x:PlaneFock n) (hn:‖x‖=1)
    (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:∀ i,0≤p i∧p i≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/10000)
    (hnear:1-ε≤(inverseL (fractionU a b c) (fractionU₂ b a c) (inversePairedProduct p) x)^2):
    ∃ ζ:ℂ,‖ζ‖=1 ∧
      ‖x-ζ • inversePairedProduct (fun i=>inverseTopProbability (inverseProductZ a b c (p i)))‖^2≤26*ε:=by
  let U:=inverseTensorMatrix (fun i:Fin n=>inverseProductBasis a b c (p i))
  let y:=Matrix.toEuclideanLin U.conjTranspose (inverseProductCoord x)
  let z:=fun i:Fin n=>inverseProductZ a b c (p i)
  have henergy:=inverseProduct_actual_energy a b c p x ha hab hbc hs hp
  obtain ⟨hyn,hy,hE⟩:=henergy
  change ‖y‖=‖x‖ at hyn
  rw [hn] at hyn
  change Matrix.toEuclideanLin U y=inverseProductCoord x at hy
  obtain ⟨htop,hgap,hlog⟩:=inverseProduct_actual_gap a b c p x hn ha hab hbc hs hp ε hε (by linarith) hnear
  have hD:=inverseProduct_D_pos a b c p ha hab hbc hs ε hε hε1 hlog
  have hz (i:Fin n):0≤z i:=(inverseLocal_line _ _ _ ((by norm_num:0<(1:ℝ)/24).trans_le (hD i)) (Real.sqrt_nonneg _)).1
  have hU:U.conjTranspose*U=1:=inverseTensorMatrix_unitary _ (fun i=>inverseProductBasis_unitary a b c (p i))
  have hUeq:U=inverseTensorMatrix (fun i:Fin n=>inverseLocalBasis (z i)):=by
    unfold U
    congr 1
    funext i
    unfold inverseProductBasis inverseLocalAllBasis
    rw [ite_eq_left (add_pos_of_pos_of_nonneg ((by norm_num:0<(1:ℝ)/24).trans_le (hD i)) (Real.sqrt_nonneg _))]
    rfl
  change (1/13)*(1-‖y (fun _=>0)‖^2)≤ε at hgap
  have hy0:y (fun _=>0)≠0:=by
    intro he
    rw [he,norm_zero,zero_pow (by decide)] at hgap
    linarith
  obtain ⟨ζ,hζ,hphase⟩:=inverseProduct_phase y hyn (fun _=>0) hy0
  refine ⟨ζ,hζ,?_⟩
  have hnorm:=inverseMatrix_unitary_norm U hU (y-ζ • inverseProductDelta (fun _=>0))
  rw [map_sub,map_smul,hy,hUeq,inverseTopBasis_tensor z hz,←inverseProductCoord_smul,←inverseProductCoord_sub,inverseProductCoord_norm] at hnorm
  rw [←hnorm] at hphase
  linarith only [hphase,hgap]

end YangEvenCuts
