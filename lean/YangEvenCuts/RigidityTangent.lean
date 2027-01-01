import YangEvenCuts.RigidityQuadraticSum
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityIndex_embed (j k:ℕ) (u:Form (2*n) k):
    rigidityIndex j (gradeEmbed u)=gradeEmbed (fun I=>if (subsetSingles I.val).card=2*j then u I else 0):=by
  classical
  ext S
  rw [rigidityIndex_apply,gradeEmbed_at,gradeEmbed_at]
  by_cases H:S.card=k
  · simp only [dif_pos H]
  · simp [H]

theorem rigidityPower_paired_support (z:Fin n→ℝ) (p:ℕ):sectorPairedSupport p (subsetPowerF (inversePairForm z) p):=by
  intro S h
  unfold subsetPowerF at h
  rw [gradeEmbed_at] at h
  split_ifs at h with hs
  · rw [inversePairForm_twoPower] at h
    by_contra! H
    have H0:∀ I:DetIndex n p,pairIndex I≠(⟨S,hs⟩:DetIndex (2*n) (2*p)):=by
      intro I He
      exact H I.val I.property (congrArg Subtype.val He).symm
    rw [embedPaired_zero _ _ H0] at h
    exact False.elim (h rfl)
  · exact False.elim (h rfl)

theorem rigidityIndex_tangent (z:Fin n→ℝ) (p j:ℕ) (x:PlaneFock n)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) x=0):
    ∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) (rigidityIndex j x)=0:=by
  intro u
  rw [←rigidityIndex_inner_self,rigidityIndex_wedge j p _ _ (rigidityPower_paired_support z p),rigidityIndex_embed j 2]
  exact htan _

theorem rigidityIndex_sub (j:ℕ) (x y:PlaneFock n):
    rigidityIndex j (x-y)=rigidityIndex j x-rigidityIndex j y:=by
  ext S
  rw [rigidityIndex_apply,PiLp.sub_apply,PiLp.sub_apply,rigidityIndex_apply,rigidityIndex_apply]
  split_ifs <;> simp

theorem rigidityIndex_paired_zero (j c:ℕ) (hj:0<j) (x:PlaneFock n) (hx:sectorPairedSupport c x):
    rigidityIndex j x=0:=by
  ext S
  by_cases H:x S=0
  · simp [rigidityIndex_apply,H]
  obtain ⟨I,hI,rfl⟩:=hx S H
  rw [rigidityIndex_apply,subsetSingles_paired,Finset.card_empty,if_neg (by omega)]
  rfl

theorem rigidityIndex_offpaired_tangent (z:Fin n→ℝ) (p j c:ℕ) (hj:0<j) (x P:PlaneFock n) (hP:sectorPairedSupport c P)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) x=0):
    ∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) (rigidityIndex j (x-P))=0:=by
  rw [rigidityIndex_sub,rigidityIndex_paired_zero j c hj P hP,sub_zero]
  exact rigidityIndex_tangent z p j x htan

end YangEvenCuts
