import YangEvenCuts.PhysicalBlockOperators
import YangEvenCuts.RotationReturnPolynomial

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def rotationGaugePhase : ℕ→ℂ
  | 0=>1
  | n+1=>(-1:ℂ)^(n+1)*rotationGaugePhase n

theorem rotationGaugePhase_star (n:ℕ) : star (rotationGaugePhase n)=rotationGaugePhase n := by
  induction n with
  | zero => simp [rotationGaugePhase]
  | succ n ih => simp [rotationGaugePhase,star_mul,ih,mul_comm]

theorem rotationGaugePhase_sq (n:ℕ) : rotationGaugePhase n*rotationGaugePhase n=1 := by
  induction n with
  | zero => simp [rotationGaugePhase]
  | succ n ih =>
    rw [rotationGaugePhase]
    calc
      _ = ((-1:ℂ)^(n+1)*(-1:ℂ)^(n+1))*(rotationGaugePhase n*rotationGaugePhase n) := by ring
      _ = 1 := by rw [← mul_pow,ih]; norm_num

theorem rotationGaugePhase_step (n:ℕ) :
    (-1:ℂ)^(n+1)*rotationGaugePhase (n+1)=rotationGaugePhase n := by
  rw [rotationGaugePhase,← mul_assoc,← mul_pow]
  norm_num

noncomputable def rotationGauge (d:ℕ) : CopyFock (Fin d)→ₗ[ℂ] CopyFock (Fin d) where
  toFun x:=WithLp.toLp 2 (fun P=>rotationGaugePhase P.1.card*x P)
  map_add' x y:=by ext P; simp [PiLp.add_apply,mul_add]
  map_smul' a x:=by ext P; simp [PiLp.smul_apply,smul_eq_mul]; ring

theorem rotationGauge_apply (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    rotationGauge d x (S,T)=rotationGaugePhase S.card*x (S,T):=rfl

theorem rotationGauge_involutive (x:CopyFock (Fin d)) :
    rotationGauge d (rotationGauge d x)=x := by
  ext P
  obtain ⟨S,T⟩:=P
  simp only [rotationGauge_apply,← mul_assoc,rotationGaugePhase_sq,one_mul]

theorem rotationGauge_inner (x y:CopyFock (Fin d)) :
    ⟪rotationGauge d x,rotationGauge d y⟫_ℂ=⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  rintro ⟨S,T⟩ _
  simp only [RCLike.inner_apply,rotationGauge_apply,map_mul]
  rw [show (starRingEnd ℂ) (rotationGaugePhase S.card)=rotationGaugePhase S.card from rotationGaugePhase_star _]
  calc
    _ = (rotationGaugePhase S.card*rotationGaugePhase S.card)*(y (S,T)*(starRingEnd ℂ) (x (S,T))) := by ring
    _ = _ := by rw [rotationGaugePhase_sq,one_mul]

noncomputable def gaugeIdentify (d:ℕ) : CopyFock (Fin d) ≃ₗ[ℂ] Reused.Fk (Fin (d+d)) where
  toLinearMap := (blockIdentify d).comp (rotationGauge d)
  invFun z:=rotationGauge d (WithLp.toLp 2 (fun P=>z (blockUnion P.1 P.2)))
  left_inv x:=by
    have he:WithLp.toLp 2 (fun P:Finset (Fin d)×Finset (Fin d)=>
          (blockIdentify d (rotationGauge d x)) (blockUnion P.1 P.2))=rotationGauge d x:=by
      ext P
      obtain ⟨S,T⟩:=P
      change blockIdentify d (rotationGauge d x) (blockUnion S T)=rotationGauge d x (S,T)
      exact blockIdentify_apply _ S T
    change rotationGauge d (WithLp.toLp 2 (fun P=> (blockIdentify d (rotationGauge d x)) (blockUnion P.1 P.2)))=x
    rw [he,rotationGauge_involutive]
  right_inv z:=by
    change blockIdentify d (rotationGauge d (rotationGauge d _))=z
    rw [rotationGauge_involutive]
    ext S
    change z (blockUnion (blockLeft S) (blockRight S))=z S
    rw [blockUnion_split]

theorem gaugeIdentify_apply (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    gaugeIdentify d x (blockUnion S T)=rotationGaugePhase S.card*x (S,T) := by
  change blockIdentify d (rotationGauge d x) (blockUnion S T)=_
  rw [blockIdentify_apply,rotationGauge_apply]

theorem gaugeIdentify_inner (x y:CopyFock (Fin d)) :
    ⟪gaugeIdentify d x,gaugeIdentify d y⟫_ℂ=⟪x,y⟫_ℂ := by
  change ⟪blockIdentify d (rotationGauge d x),blockIdentify d (rotationGauge d y)⟫_ℂ=_
  rw [blockIdentify_inner,rotationGauge_inner]

theorem physicalTransfer_gauge (i:Fin d) (x:CopyFock (Fin d)) :
    physicalTransfer i (gaugeIdentify d x)=gaugeIdentify d (copyTransfer i x) := by
  ext U
  rw [← blockUnion_split U]
  let S:=blockLeft U
  let T:=blockRight U
  change physicalTransfer i (blockIdentify d (rotationGauge d x)) (blockUnion S T)=
    gaugeIdentify d (copyTransfer i x) (blockUnion S T)
  rw [physicalTransfer_apply,gaugeIdentify_apply,copyTransfer_apply,copyTransfer_apply]
  by_cases h:i∉S ∧ i∈T
  · simp only [h.1,h.2,not_false_eq_true,and_self,if_true,rotationGauge_apply,Finset.card_insert_of_notMem h.1]
    calc
      _ = ((-1:ℂ)^(S.card+1)*rotationGaugePhase (S.card+1))*
        (Reused.sg i S*Reused.sg i (T.erase i)*x (insert i S,T.erase i)) := by ring
      _ = _ := by rw [rotationGaugePhase_step]
  · simp [h]

theorem physicalTransfer_star_gauge (i:Fin d) (x:CopyFock (Fin d)) :
    star (physicalTransfer i) (gaugeIdentify d x)=gaugeIdentify d (star (copyTransfer i) x) := by
  ext U
  rw [← blockUnion_split U]
  let S:=blockLeft U
  let T:=blockRight U
  change star (physicalTransfer i) (blockIdentify d (rotationGauge d x)) (blockUnion S T)=
    gaugeIdentify d (star (copyTransfer i) x) (blockUnion S T)
  rw [physicalTransfer_star_apply,gaugeIdentify_apply,copyTransfer_star_apply,copyTransfer_star_apply]
  by_cases h:i∈S ∧ i∉T
  · have hc:S.card=(S.erase i).card+1:=by rw [Finset.card_erase_of_mem h.1]; have :=Finset.card_pos.mpr ⟨i,h.1⟩; omega
    rw [if_pos h,if_pos h,rotationGauge_apply]
    calc
      _ = ((-1:ℂ)^S.card*rotationGaugePhase (S.erase i).card)*
        (Reused.sg i (S.erase i)*Reused.sg i T*x (S.erase i,insert i T)) := by ring
      _ = _ := by congr 1; rw [hc]; rfl
  · simp [h]

theorem physicalTransfer_conj (i:Fin d) :
    (gaugeIdentify d).conj (copyTransfer i)=physicalTransfer i := by
  ext y
  obtain ⟨x,rfl⟩:=(gaugeIdentify d).surjective y
  simp [physicalTransfer_gauge]

theorem physicalTransfer_star_conj (i:Fin d) :
    (gaugeIdentify d).conj (star (copyTransfer i))=star (physicalTransfer i) := by
  ext y
  obtain ⟨x,rfl⟩:=(gaugeIdentify d).surjective y
  simp [physicalTransfer_star_gauge]

theorem physicalLocalRotation_conj (i:Fin d) (a b:ℝ) :
    (gaugeIdentify d).conj (generalRotation (copyTransfer i) a b)=
      generalRotation (physicalTransfer i) a b := by
  unfold generalRotation
  change (gaugeIdentify d).conj (1+_+_)=_
  rw [map_add,map_add,map_smul,map_smul,map_add,map_sub]
  -- The linear version of conjugation preserves operator multiplication.
  rw [show (gaugeIdentify d).conj (1:CopyOp (Fin d))=1 by ext x; simp,
    show (gaugeIdentify d).conj (copyTransfer i*star (copyTransfer i))=
      (gaugeIdentify d).conj (copyTransfer i)*(gaugeIdentify d).conj (star (copyTransfer i)) by ext x; simp [mul_apply_eq_comp],
    show (gaugeIdentify d).conj (star (copyTransfer i)*copyTransfer i)=
      (gaugeIdentify d).conj (star (copyTransfer i))*(gaugeIdentify d).conj (copyTransfer i) by ext x; simp [mul_apply_eq_comp],
    physicalTransfer_conj,physicalTransfer_star_conj]

end
end YangEvenCuts
