import YangEvenCuts.VolumeSlotPermutations
import YangEvenCuts.TransferConstant
import YangEvenCuts.GradeExponentialWeight

/-! Assembly of all six slotwise transfer estimates for the actual
real Hessian, at the exact finite K_* of the manuscript. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertWH (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertWH (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem weighted_slot_max {n k l m:ℕ} (w:Form (2*n) 2) (hw:IsUnit w)
    (hbase:k+l+m=2*n) (M R₁ R₂ C u:ℝ)
    (hM:M=maxVolume (2*n) k l m) (hMp:0<M) (hR₁:0<R₁) (hR₂:0<R₂) (hC:0≤C)
    (hu₁:u/Real.sqrt R₁∈Set.Icc 0 orderedRadius) (hu₂:u/Real.sqrt R₂∈Set.Icc 0 orderedRadius)
    (hK:slotTransferMax (2*n) k l m R₁ R₂≤C)
    (z:HilbertForm (2*n) m) (hz:‖z‖=1) (x:HilbertForm (2*n) k) :
    ‖gradeExpWeight w u R₂ (bilinRiesz (shiftedVolumeBilin hbase M z) x)‖^2≤
      8*C*‖gradeExpWeight w u R₁ x‖^2 := by
  rw [gradeExpWeight_normSq _ _ _ hR₂,gradeExpWeight_normSq _ _ _ hR₁,hM]
  rw [hM] at hMp
  exact physical_slot_transfer_maximum w hw hbase R₁ R₂ C u hR₁ hR₂ hC hMp hu₁ hu₂ z hz
    (fun h q he => (slotTransferMax_bound _ _ _ _ _ _ h q he).trans hK) x

section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "n" => r+s+t
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem volumeHessian_weighted (w:Form d 2) (hw:IsUnit w)
    (R₁ R₂ R₃ u:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hR₃:0<R₃)
    (hu₁:u/Real.sqrt R₁∈Set.Icc 0 orderedRadius)
    (hu₂:u/Real.sqrt R₂∈Set.Icc 0 orderedRadius)
    (hu₃:u/Real.sqrt R₃∈Set.Icc 0 orderedRadius)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (p:RealThreeSum X Y Z) :
    embedWeightNorm (gradeExpWeight w u R₁) (gradeExpWeight w u R₂) (gradeExpWeight w u R₃)
      (volumeHessian (maxVolume d (2*r) (2*s) (2*t)) x y z p)≤
      8*transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃*
        embedWeightNorm (gradeExpWeight w u R₁) (gradeExpWeight w u R₂) (gradeExpWeight w u R₃) p := by
  let M := maxVolume d (2*r) (2*s) (2*t)
  let C := transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃
  have hM : 0<M := maxVolume_pos r s t
  have hC : 0≤C := (by norm_num : (0:ℝ)≤1).trans (transferConstant_ge_one _ _ _ _ _ _ _ hM)
  obtain ⟨h12,h21,h13,h31,h23,h32⟩ := transferConstant_ge_slots d (2*r) (2*s) (2*t) R₁ R₂ R₃
  have e21 : M=maxVolume d (2*s) (2*r) (2*t) :=
    maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul r) (even_two_mul s)
  have e13 : M=maxVolume d (2*r) (2*t) (2*s) :=
    maxVolume_swap23 (by omega) (by omega) (by omega) (even_two_mul s) (even_two_mul t)
  have e31 : M=maxVolume d (2*t) (2*r) (2*s) :=
    e13.trans (maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul r) (even_two_mul t))
  have e23 : M=maxVolume d (2*s) (2*t) (2*r) :=
    e21.trans (maxVolume_swap23 (by omega) (by omega) (by omega) (even_two_mul r) (even_two_mul t))
  have e32 : M=maxVolume d (2*t) (2*s) (2*r) :=
    e23.trans (maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul s) (even_two_mul t))
  change embedWeightNorm _ _ _ (blockHessian (realVolume M) x y z p)≤8*C*_
  apply blockHessian_embed_weighted
  · intro v
    rw [realVolume_slot21]
    exact weighted_slot_max w hw (by omega) M R₂ R₁ C u e21 hM hR₂ hR₁ hC hu₂ hu₁ h21 z hz v
  · intro v
    rw [realVolume_slot31]
    exact weighted_slot_max w hw (by omega) M R₃ R₁ C u e31 hM hR₃ hR₁ hC hu₃ hu₁ h31 y hy v
  · intro v
    rw [realVolume_slot12]
    exact weighted_slot_max w hw (by omega) M R₁ R₂ C u rfl hM hR₁ hR₂ hC hu₁ hu₂ h12 z hz v
  · intro v
    rw [realVolume_slot32]
    exact weighted_slot_max w hw (by omega) M R₃ R₂ C u e32 hM hR₃ hR₂ hC hu₃ hu₂ h32 x hx v
  · intro v
    rw [realVolume_slot13]
    exact weighted_slot_max w hw (by omega) M R₁ R₃ C u e13 hM hR₁ hR₃ hC hu₁ hu₃ h13 y hy v
  · intro v
    rw [realVolume_slot23]
    exact weighted_slot_max w hw (by omega) M R₂ R₃ C u e23 hM hR₂ hR₃ hC hu₂ hu₃ h23 x hx v

#print axioms volumeHessian_weighted
end
end YangEvenCuts
