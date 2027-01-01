import YangEvenCuts.TransportVolumeBound
import YangEvenCuts.TransportSignedGrade
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def transportPhase (A:EndOp E) (R u:ℝ) (x:E):E :=
  transportSymbol A (fun a=>Complex.exp (Complex.I*(u*(Real.log ((a-1)/R)/2):ℝ))) x

theorem transportPhase_norm (A:EndOp E) (R u:ℝ) (x:E):‖transportPhase A R u x‖=‖x‖ :=
  transportSymbol_exp A R u x

theorem transportPhase_fixed (A Q:EndOp E) (R u:ℝ) (x:E)
    (h:Q*(alN A+1)=(alN A+1)*Q) (hx:Q x=x):
    Q (transportPhase A R u x)=transportPhase A R u x :=
  transportSymbol_fixed A Q _ x h hx

theorem transportPhase_central (A:EndOp E) (R eps u:ℝ) (x:E)
    (hx:pairCentralProj A R eps x=x):
    pairCentralProj A R eps (transportPhase A R u x)=transportPhase A R u x :=
  transportSymbol_central A R eps _ x hx
end

section
variable {d k l m:ℕ}
local notation "H" => Reused.Fk (Fin d)

theorem transport_volume_character_bound (A B C V U Z:EndOp H) (x y z:H)
    (R S T D ρ:ℝ) (hD:0<D) (hρ:0≤ρ) (hk:k≤d) (hl:l≤d) (hm:m≤d)
    (hmax:maxVolume d k l m≤ρ*D) (hx:‖x‖≤1) (hy:‖y‖≤1) (hz:‖z‖≤1)
    (hV:∀ a,‖V a‖≤‖a‖) (hU:∀ a,‖U a‖≤‖a‖) (hZ:∀ a,‖Z a‖≤‖a‖)
    (hgV:∀ u,gradeProject d k (V (transportPhase A R u x))=V (transportPhase A R u x))
    (hgU:∀ u,gradeProject d l (U (transportPhase B S u y))=U (transportPhase B S u y))
    (hgZ:∀ u,gradeProject d m (Z (transportPhase C T u z))=Z (transportPhase C T u z))
    (u v:ℝ):
    ‖transportVolumeSymbol A B C V U Z x y z R S T D (transportCharacter (u,v))‖≤ρ:=by
  rw [transport_volume_expansion]
  change ‖fullVolume (V (transportPhase A R u x)) (U (transportPhase B S v y)) (Z (transportPhase C T (-u-v) z))/(D:ℂ)‖≤ρ
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,div_le_iff₀ hD]
  have h₁:‖V (transportPhase A R u x)‖≤1:=(hV _).trans ((transportPhase_norm A R u x).le.trans hx)
  have h₂:‖U (transportPhase B S v y)‖≤1:=(hU _).trans ((transportPhase_norm B S v y).le.trans hy)
  have h₃:‖Z (transportPhase C T (-u-v) z)‖≤1:=(hZ _).trans ((transportPhase_norm C T (-u-v) z).le.trans hz)
  apply (transport_volume_grade_bound hk hl hm _ _ _ (hgV u) (hgU v) (hgZ (-u-v))).trans
  have hM:0≤maxVolume d k l m:=maxVolume_nonneg hk hl hm
  calc
    _≤maxVolume d k l m*1*1*1:=by gcongr
    _≤ρ*D:=by simpa using hmax
end

section
variable {n b m:ℕ}
attribute [local irreducible] gradeProject transportShift transportP transportPhase twoFormLower gradeEmbed
theorem transport_phase_shift_grade (w:Form (2*n) 2) (R u:ℝ) (l:ℤ) (hl:(m:ℤ)=b+l)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x):
    gradeProject (2*n) (2*m) (transportShift (transportP w R) l (transportPhase (twoFormLower w) R u x))=
      transportShift (transportP w R) l (transportPhase (twoFormLower w) R u x):=by
  have h:=@transportPhase_fixed (PlaneFock n) _ _ _ (twoFormLower w) (gradeProject (2*n) (2*b)) R u x (gradeProject_comm_gram w) hx
  obtain ⟨a,ha⟩:=transport_grade_fixed_exists _ h
  rw [←ha]
  exact transport_shift_grade_fixed w R l hl a
end
end YangEvenCuts
