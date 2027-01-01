import YangEvenCuts.HessianGap
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The actual self-adjoint real block Hessian on the Hilbert direct sum,
with a simple eigenvalue one and quadratic upper bound 1/2 off its line. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {U V W:Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

abbrev RealThreeSum (U V W:Type*) := WithLp 2 (U × WithLp 2 (V × W))

noncomputable def realThreeVec (u:U) (v:V) (w:W) : RealThreeSum U V W :=
  WithLp.toLp 2 (u,WithLp.toLp 2 (v,w))

noncomputable def blockHessian (B:RealTrilinear U V W) (x:U) (y:V) (z:W) :
    RealThreeSum U V W →ₗ[ℝ] RealThreeSum U V W where
  toFun p := realThreeVec
    ((1/2:ℝ) • (bilinRiesz (slot12 B z).flip p.snd.fst+bilinRiesz (slot13 B y).flip p.snd.snd))
    ((1/2:ℝ) • (bilinRiesz (slot12 B z) p.fst+bilinRiesz (slot23 B x).flip p.snd.snd))
    ((1/2:ℝ) • (bilinRiesz (slot13 B y) p.fst+bilinRiesz (slot23 B x) p.snd.fst))
  map_add' p q := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.fst_add,
        WithLp.add_fst,WithLp.add_snd,map_add,smul_add]
      abel
    · apply WithLp.ofLp_injective
      apply Prod.ext <;> simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,
        WithLp.add_fst,WithLp.add_snd,map_add,smul_add] <;> abel
  map_smul' a p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,
        WithLp.smul_fst,WithLp.smul_snd,map_smul,← smul_add,smul_smul,RingHom.id_apply]
      rw [mul_comm (1/2:ℝ) a]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;> simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_smul,
        Prod.smul_fst,Prod.smul_snd,WithLp.smul_fst,WithLp.smul_snd,map_smul,
        ← smul_add,smul_smul,RingHom.id_apply] <;> rw [mul_comm (1/2:ℝ) a]

theorem threeSum_sq_norm (p:RealThreeSum U V W) :
    ‖p‖^2=‖p.fst‖^2+‖p.snd.fst‖^2+‖p.snd.snd‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2 p,WithLp.prod_norm_sq_eq_of_L2 p.snd]
  ring

theorem blockHessian_inner (B:RealTrilinear U V W) (x:U) (y:V) (z:W) (p q:RealThreeSum U V W) :
    ⟪blockHessian B x y z p,q⟫_ℝ =
      (B q.fst p.snd.fst z+B p.fst q.snd.fst z+
       B q.fst y p.snd.snd+B p.fst y q.snd.snd+
       B x q.snd.fst p.snd.snd+B x p.snd.fst q.snd.snd)/2 := by
  simp only [blockHessian,LinearMap.coe_mk,AddHom.coe_mk,realThreeVec,WithLp.prod_inner_apply,
    WithLp.ofLp_toLp,inner_smul_left,conj_trivial,inner_add_left,bilinRiesz_inner,
    LinearMap.flip_apply,slot12,slot13,slot23,LinearMap.coe_mk,AddHom.coe_mk]
  change _ = (B q.ofLp.1 p.snd.fst z+B p.fst q.ofLp.2.ofLp.1 z+
    B q.ofLp.1 y p.snd.snd+B p.fst y q.ofLp.2.ofLp.2+
    B x q.ofLp.2.ofLp.1 p.snd.snd+B x p.snd.fst q.ofLp.2.ofLp.2)/2
  ring

theorem blockHessian_symmetric (B:RealTrilinear U V W) (x:U) (y:V) (z:W) :
    (blockHessian B x y z).IsSymmetric := by
  intro p q
  rw [real_inner_comm (blockHessian B x y z q) p,blockHessian_inner,blockHessian_inner]
  ring

theorem blockHessian_quadratic (B:RealTrilinear U V W) (x:U) (y:V) (z:W) (p:RealThreeSum U V W) :
    ⟪blockHessian B x y z p,p⟫_ℝ =
      B p.fst p.snd.fst z+B p.fst y p.snd.snd+B x p.snd.fst p.snd.snd := by
  rw [blockHessian_inner]
  ring

theorem blockHessian_top (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x:U) (y:V) (z:W) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) (hm:B x y z=1) :
    blockHessian B x y z (realThreeVec x y z)=realThreeVec x y z := by
  have h12 := slot12_bound B hB z hz
  have h13 := slot13_bound B hB y hy
  have h23 := slot23_bound B hB x hx
  have h21 := bilinRiesz_attains (slot12 B z) h12 x y hx hy hm
  have h31 := bilinRiesz_attains (slot13 B y) h13 x z hx hz hm
  have h32 := bilinRiesz_attains (slot23 B x) h23 y z hy hz hm
  have h12' := bilinRiesz_attains (slot12 B z).flip (fun v u => by simpa [LinearMap.flip_apply,mul_comm] using h12 u v) y x hy hx hm
  have h13' := bilinRiesz_attains (slot13 B y).flip (fun w u => by simpa [LinearMap.flip_apply,mul_comm] using h13 u w) z x hz hx hm
  have h23' := bilinRiesz_attains (slot23 B x).flip (fun w v => by simpa [LinearMap.flip_apply,mul_comm] using h23 v w) z y hz hy hm
  change realThreeVec ((1/2:ℝ) • (bilinRiesz (slot12 B z).flip y+bilinRiesz (slot13 B y).flip z))
    ((1/2:ℝ) • (bilinRiesz (slot12 B z) x+bilinRiesz (slot23 B x).flip z))
    ((1/2:ℝ) • (bilinRiesz (slot13 B y) x+bilinRiesz (slot23 B x) y))=_
  rw [h21,h31,h32,h12',h13',h23',← two_smul ℝ x,← two_smul ℝ y,← two_smul ℝ z]
  simp [smul_smul]

theorem blockHessian_gap (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x:U) (y:V) (z:W) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) (hm:B x y z=1)
    (p:RealThreeSum U V W) (hp:⟪realThreeVec x y z,p⟫_ℝ=0) :
    ⟪blockHessian B x y z p,p⟫_ℝ≤‖p‖^2/2 := by
  rw [blockHessian_quadratic,threeSum_sq_norm]
  apply hessian_quadratic_gap B hB x p.fst y p.snd.fst z p.snd.snd hx hy hz hm
  change ⟪x,p.fst⟫_ℝ+(⟪y,p.snd.fst⟫_ℝ+⟪z,p.snd.snd⟫_ℝ)=0 at hp
  linarith

end
end YangEvenCuts
