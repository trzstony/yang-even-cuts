import YangEvenCuts.EnvelopeTopPairing

namespace YangEvenCuts
open scoped BigOperators

theorem fockD_wedge {d:ℕ} (b:Fin d→ℝ) (x y:Reused.Fk (Fin d)) :
    fockD b (wedgeFock x y)=wedgeFock (fockD b x) (fockD b y) := by
  ext S
  rw [fockD_apply,wedgeFock_apply,wedgeFock_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [fockD_apply,fockD_apply]
  unfold wedgeKernel
  split_ifs with h
  · have he : fockWeight b S=fockWeight b I*fockWeight b J := by
      rw [← h.2]; exact Finset.prod_union h.1
    rw [he]
    ring
  · ring

theorem fockD_const_inverse {d:ℕ} (a:ℝ) (ha:a≠0) (x:Reused.Fk (Fin d)) :
    fockD (fun _=>a) (fockD (fun _=>a⁻¹) x)=x := by
  rw [← mul_apply_eq_comp,fockD_mul]
  simp only [mul_inv_cancel₀ ha]
  rw [fockD_one,one_apply_eq_self]

theorem wedgeFock_even {d:ℕ} (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) (hy:IsEvenFock y) :
    IsEvenFock (wedgeFock x y) := by
  intro S hs
  rw [wedgeFock_apply]
  apply Finset.sum_eq_zero
  intro I hI
  apply Finset.sum_eq_zero
  intro J hJ
  unfold wedgeKernel
  split_ifs with h
  · by_cases hi:Even I.card
    · have hj:¬Even J.card:=by
        intro hj
        apply hs
        rw [← h.2,Finset.card_union_of_disjoint h.1]
        exact hi.add hj
      rw [hy J hj,mul_zero]
    · rw [hx I hi,mul_zero,zero_mul]
  · ring

theorem fractionV_complement (a:ℝ) : fractionV (1-a)=fractionV a := by
  unfold fractionV
  congr 2
  ring

noncomputable def fracNormScale (a:ℝ) := Real.sqrt (1-a)

theorem fracNormScale_pos (a:ℝ) (ha:a<1) : 0<fracNormScale a:=Real.sqrt_pos.2 (by linarith)

theorem fractionG_scale (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (h:a+b+c=1) :
    dilationG (fractionU a b c)=fracNormScale a*fracNormScale b/fracNormScale (a+b) := by
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hab:a+b<1:=by linarith
  have hweights:=fractionWeights_exact a b c ha hb hc h
  have he:(dilationG (fractionU a b c))^2=(fracNormScale a*fracNormScale b/fracNormScale (a+b))^2 := by
    rw [hweights.2.2.2.1,div_pow,mul_pow]
    unfold fracNormScale
    rw [Real.sq_sqrt (by linarith : 0≤1-a),Real.sq_sqrt (by linarith : 0≤1-b),Real.sq_sqrt (by linarith : 0≤1-(a+b))]
    rw [show 1-(a+b)=c by linarith]
  exact le_antisymm (le_of_sq_le_sq he.le (by unfold fracNormScale; positivity))
    (le_of_sq_le_sq he.ge (dilationG_pos _).le)

noncomputable def fractionMerge {d:ℕ} (a b:ℝ) (x y:Reused.Fk (Fin d)) : Reused.Fk (Fin d) :=
  fockD (fun _=>(fractionV (a+b))⁻¹)
    (wedgeFock (fockD (fun _=>fractionV a) x) (fockD (fun _=>fractionV b) y))

theorem fractionMerge_even {d:ℕ} (a b:ℝ) (x y:Reused.Fk (Fin d))
    (hx:IsEvenFock x) (hy:IsEvenFock y) : IsEvenFock (fractionMerge a b x y) :=
  fockD_even _ _ (wedgeFock_even _ _ (fockD_even _ _ hx) (fockD_even _ _ hy))

theorem fractionMerge_weighted {d:ℕ} (a b:ℝ) (ha:0<a) (hb:0<b) (hab:a+b<1)
    (x y:Reused.Fk (Fin d)) :
    fockD (fun _=>fractionV (a+b)) (fractionMerge a b x y)=
      wedgeFock (fockD (fun _=>fractionV a) x) (fockD (fun _=>fractionV b) y) := by
  unfold fractionMerge
  exact fockD_const_inverse _ (fractionV_pos _ (by positivity) hab).ne' _

theorem fractionMerge_bound {d:ℕ} (a b:ℝ) (ha:0<a) (hb:0<b) (hab:a+b<1)
    (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) (hy:IsEvenFock y) :
    ‖fractionMerge a b x y‖^2≤
      (fracNormScale a)^d*(fracNormScale b)^d/(fracNormScale (a+b))^d*‖x‖^2*‖y‖^2 := by
  let c:=1-(a+b)
  have hc:0<c:=by unfold c; linarith
  have he:a+b+c=1:=by unfold c; ring
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  have hw:=fractionWeights_exact a b c ha hb hc he
  have hvo:fractionV c=fractionV (a+b):=fractionV_complement (a+b)
  have H:=weightedWedge_even (fun _ :Fin d=>u) (fun _=>v) x y
    (fun _=>hw.1) (fun _=>hw.2.1) hx hy
  change 0<u ∧ 0<v ∧ u*v<1 ∧ (dilationG u)^2=(1-a)*(1-b)/c ∧
    weightedA u v=fractionV a/fractionV c ∧ weightedB u v=fractionV b/fractionV c at hw
  unfold fractionMerge
  rw [fockD_wedge,← mul_apply_eq_comp,← mul_apply_eq_comp,fockD_mul,fockD_mul]
  rw [hw.2.2.2.2.1,hw.2.2.2.2.2,hvo,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  have heq1:(fractionV (a+b))⁻¹*fractionV a=fractionV a/fractionV (a+b):=by ring
  have heq2:(fractionV (a+b))⁻¹*fractionV b=fractionV b/fractionV (a+b):=by ring
  simp only [heq1,heq2]
  rw [fractionG_scale a b c ha hb hc he,div_pow,mul_pow] at H
  exact H

end YangEvenCuts
