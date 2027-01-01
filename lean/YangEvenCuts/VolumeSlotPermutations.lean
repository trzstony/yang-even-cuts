import YangEvenCuts.MaximumSymmetry
import YangEvenCuts.VolumeHessianOperator

/-! The six actual off-diagonal Hessian maps are the shifted-volume
bilinear Riesz maps, with the correct permutation of the even grades. -/
namespace YangEvenCuts
noncomputable local instance realHilbertPerm (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPerm (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

theorem realVolume_slot12 (M:ℝ) (z:Z) :
    slot12 (realVolume M) z=shiftedVolumeBilin (by omega : 2*r+2*s+2*t=d) M z := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  change realVolume M x y z=shiftedVolumeBilin _ M z x y
  rw [realVolume_apply,volume3_fullVolume,shiftedVolumeBilin_apply]

theorem realVolume_slot21 (M:ℝ) (z:Z) :
    (slot12 (realVolume M) z).flip=shiftedVolumeBilin (by omega : 2*s+2*r+2*t=d) M z := by
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro x
  change realVolume M x y z=shiftedVolumeBilin _ M z y x
  rw [realVolume_apply,volume3_fullVolume,shiftedVolumeBilin_apply,fullVolume_swap12 _ _ _ (even_two_mul r)]

theorem realVolume_slot13 (M:ℝ) (y:Y) :
    slot13 (realVolume M) y=shiftedVolumeBilin (by omega : 2*r+2*t+2*s=d) M y := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro z
  change realVolume M x y z=shiftedVolumeBilin _ M y x z
  rw [realVolume_apply,volume3_fullVolume,shiftedVolumeBilin_apply,fullVolume_swap23 _ _ _ (even_two_mul s)]

theorem realVolume_slot31 (M:ℝ) (y:Y) :
    (slot13 (realVolume M) y).flip=shiftedVolumeBilin (by omega : 2*t+2*r+2*s=d) M y := by
  apply LinearMap.ext; intro z
  apply LinearMap.ext; intro x
  change realVolume M x y z=shiftedVolumeBilin _ M y z x
  rw [realVolume_apply,volume3_fullVolume,shiftedVolumeBilin_apply,fullVolume_swap23 _ _ _ (even_two_mul s),
    fullVolume_swap12 _ _ _ (even_two_mul r)]

theorem realVolume_slot23 (M:ℝ) (x:X) :
    slot23 (realVolume M) x=shiftedVolumeBilin (by omega : 2*s+2*t+2*r=d) M x := by
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro z
  change realVolume M x y z=shiftedVolumeBilin _ M x y z
  rw [realVolume_apply,volume3_fullVolume,shiftedVolumeBilin_apply,fullVolume_swap12 _ _ _ (even_two_mul r),
    fullVolume_swap23 _ _ _ (even_two_mul r)]

theorem realVolume_slot32 (M:ℝ) (x:X) :
    (slot23 (realVolume M) x).flip=shiftedVolumeBilin (by omega : 2*t+2*s+2*r=d) M x := by
  apply LinearMap.ext; intro z
  apply LinearMap.ext; intro y
  change realVolume M x y z=shiftedVolumeBilin _ M x z y
  rw [realVolume_apply,volume3_fullVolume,shiftedVolumeBilin_apply,fullVolume_swap12 _ _ _ (even_two_mul r),
    fullVolume_swap23 _ _ _ (even_two_mul r),fullVolume_swap12 _ _ _ (even_two_mul s)]

end
end YangEvenCuts
