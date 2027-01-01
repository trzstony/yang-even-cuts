import YangEvenCuts.PrimitiveRaisedOrthogonality
import YangEvenCuts.PrimitiveGramIdentity

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

def matrixLevelSubmodule (d j:ℕ) : Submodule ℂ (CopyFock (Fin d)) where
  carrier := {x | MatrixLevel j x}
  zero_mem' := by intro S T _; rfl
  add_mem' := by
    intro x y hx hy S T H
    rw [PiLp.add_apply,hx S T H,hy S T H,add_zero]
  smul_mem' := by
    intro a x hx S T H
    rw [PiLp.smul_apply,hx S T H,smul_zero]

noncomputable def primitiveSubmodule (d j:ℕ) : Submodule ℂ (CopyFock (Fin d)) :=
  matrixLevelSubmodule d j ⊓ LinearMap.ker (primitiveC d)

theorem mem_primitiveSubmodule (x:CopyFock (Fin d)) (j:ℕ) :
    x∈primitiveSubmodule d j ↔ MatrixLevel j x ∧ primitiveC d x=0 := Iff.rfl

noncomputable def primitiveProjection (d j:ℕ) : CopyOp (Fin d) :=
  (primitiveSubmodule d j).starProjection.toLinearMap

theorem primitiveProjection_mem (x:CopyFock (Fin d)) (j:ℕ) :
    MatrixLevel j (primitiveProjection d j x) ∧ primitiveC d (primitiveProjection d j x)=0 :=
  (mem_primitiveSubmodule _ _).mp (Submodule.starProjection_apply_mem _ _)

theorem primitiveProjection_eq_of_orthogonal (x v:CopyFock (Fin d)) (j:ℕ)
    (hv:MatrixLevel j v) (hp:primitiveC d v=0)
    (ho:∀w:CopyFock (Fin d),MatrixLevel j w→primitiveC d w=0→⟪x-v,w⟫_ℂ=0) :
    primitiveProjection d j x=v := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_primitiveSubmodule v j).mpr ⟨hv,hp⟩)
  intro w hw
  obtain ⟨hwL,hwP⟩:=(mem_primitiveSubmodule w j).mp hw
  exact ho w hwL hwP

theorem primitive_level_zero (x:CopyFock (Fin d)) (hx:MatrixLevel 0 x) :
    primitiveProjection d 0 x=x := by
  apply primitiveProjection_eq_of_orthogonal x x 0 hx (primitiveC_zero_level x hx)
  intro w _ _
  simp

theorem primitive_level_split (x:CopyFock (Fin d)) (j:ℕ) (hx:MatrixLevel (j+1) x) :
    ∃ y:CopyFock (Fin d), MatrixLevel j y ∧
       x=primitiveProjection d (j+1) x+primitiveU d y := by
  let R:Submodule ℂ (CopyFock (Fin d)):=(matrixLevelSubmodule d j).map (primitiveU d)
  let w:=R.starProjection x
  have hw:w∈R:=Submodule.starProjection_apply_mem _ _
  obtain ⟨y,hy,hyw⟩:=Submodule.mem_map.mp hw
  have hy':MatrixLevel j y:=hy
  let v:=x-w
  have hwL:MatrixLevel (j+1) w:=by rw [← hyw]; exact primitiveU_level y j hy'
  have hv:MatrixLevel (j+1) v:=(matrixLevelSubmodule d (j+1)).sub_mem hx hwL
  have hvo:v∈Rᗮ:=Submodule.sub_starProjection_mem_orthogonal (K:=R) x
  have hCv:MatrixLevel j (primitiveC d v):=primitiveC_level v j hv
  have hu:primitiveU d (primitiveC d v)∈R:=Submodule.mem_map.mpr ⟨_,hCv,rfl⟩
  have hzero:⟪primitiveU d (primitiveC d v),v⟫_ℂ=0:=(R.mem_orthogonal v).mp hvo _ hu
  have hstar:star (primitiveU d)=primitiveC d:=by rw [← primitiveC_star,star_star]
  have hp:primitiveC d v=0:=by
    rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,hstar,inner_self_eq_zero] at hzero
    exact hzero
  have hproj:primitiveProjection d (j+1) x=v:=by
    apply primitiveProjection_eq_of_orthogonal x v _ hv hp
    intro z hz hzP
    have he:x-v=w:=by unfold v; abel
    rw [he,← hyw,← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,hstar,hzP,inner_zero_right]
  refine ⟨y,hy',?_⟩
  rw [hproj,hyw]
  exact (sub_add_cancel x w).symm

end
end YangEvenCuts
