import YangEvenCuts.HessianOperator
import YangEvenCuts.VolumeHessian

namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem half_add_sq_bound (a b:E) (A B:ℝ) (hA:0≤A) (hB:0≤B)
    (ha:‖a‖≤A) (hb:‖b‖≤B) :
    ‖(1/2:ℝ) • (a+b)‖^2≤(A^2+B^2)/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hh : 0≤(1/2:ℝ)*‖a+b‖ := by positivity
  have h : (1/2:ℝ)*‖a+b‖≤(A+B)/2 := by linarith [norm_add_le a b]
  have hsq := pow_le_pow_left₀ hh h 2
  nlinarith [sq_nonneg (A-B)]

end
section
variable {U V W:Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem blockHessian_contract (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x:U) (y:V) (z:W) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (p:RealThreeSum U V W) : ‖blockHessian B x y z p‖≤‖p‖ := by
  have h12 := slot12_bound B hB z hz
  have h13 := slot13_bound B hB y hy
  have h23 := slot23_bound B hB x hx
  have h1 := half_add_sq_bound
    (bilinRiesz (slot12 B z).flip p.snd.fst) (bilinRiesz (slot13 B y).flip p.snd.snd)
    ‖p.snd.fst‖ ‖p.snd.snd‖ (norm_nonneg _) (norm_nonneg _)
    (bilinRiesz_contract _ (fun v u => by simpa [LinearMap.flip_apply,mul_comm] using h12 u v) _)
    (bilinRiesz_contract _ (fun w u => by simpa [LinearMap.flip_apply,mul_comm] using h13 u w) _)
  have h2 := half_add_sq_bound
    (bilinRiesz (slot12 B z) p.fst) (bilinRiesz (slot23 B x).flip p.snd.snd)
    ‖p.fst‖ ‖p.snd.snd‖ (norm_nonneg _) (norm_nonneg _)
    (bilinRiesz_contract _ h12 _) (bilinRiesz_contract _ (fun w v => by simpa [LinearMap.flip_apply,mul_comm] using h23 v w) _)
  have h3 := half_add_sq_bound
    (bilinRiesz (slot13 B y) p.fst) (bilinRiesz (slot23 B x) p.snd.fst)
    ‖p.fst‖ ‖p.snd.fst‖ (norm_nonneg _) (norm_nonneg _)
    (bilinRiesz_contract _ h13 _) (bilinRiesz_contract _ h23 _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [threeSum_sq_norm,threeSum_sq_norm]
  change ‖(1/2:ℝ) • (bilinRiesz (slot12 B z).flip p.snd.fst+bilinRiesz (slot13 B y).flip p.snd.snd)‖^2+
    ‖(1/2:ℝ) • (bilinRiesz (slot12 B z) p.fst+bilinRiesz (slot23 B x).flip p.snd.snd)‖^2+
    ‖(1/2:ℝ) • (bilinRiesz (slot13 B y) p.fst+bilinRiesz (slot23 B x) p.snd.fst)‖^2 ≤ _
  linarith

theorem blockHessian_simple_one (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x:U) (y:V) (z:W) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) (hm:B x y z=1)
    (p:RealThreeSum U V W) (hp:blockHessian B x y z p=p) :
    ∃ a:ℝ,p=a • realThreeVec x y z := by
  let e := realThreeVec x y z
  have he : ‖e‖^2=3 := by rw [threeSum_sq_norm]; change ‖x‖^2+‖y‖^2+‖z‖^2=3; rw [hx,hy,hz]; norm_num
  let a := ⟪e,p⟫_ℝ/3
  let q := p-a • e
  have hq : ⟪e,q⟫_ℝ=0 := by
    change ⟪e,p-a • e⟫_ℝ=0
    rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,he]
    change ⟪e,p⟫_ℝ-⟪e,p⟫_ℝ/3*3=0
    ring
  have htop : blockHessian B x y z e=e := blockHessian_top B hB x y z hx hy hz hm
  have hqe : blockHessian B x y z q=q := by dsimp [q]; rw [map_sub,map_smul,hp,htop]
  have hg := blockHessian_gap B hB x y z hx hy hz hm q hq
  rw [hqe,real_inner_self_eq_norm_sq] at hg
  have hzero : q=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg q] : ‖q‖=0)
  exact ⟨a,sub_eq_zero.mp hzero⟩

end
end YangEvenCuts
