import YangEvenCuts.RigiditySeparatedData
namespace YangEvenCuts
open Filter Topology
set_option maxHeartbeats 900000

def RigidityBadDatum.weaken {r s t:ℕ} {a b:ℝ} (U:RigidityBadDatum r s t a) (h:a≤b):RigidityBadDatum r s t b where
  X:=U.X
  Y:=U.Y
  Z:=U.Z
  w:=U.w
  ξ:=U.ξ
  hx:=U.hx
  hy:=U.hy
  hz:=U.hz
  hx1:=U.hx1
  hy1:=U.hy1
  hz1:=U.hz1
  hvol:=U.hvol
  hw:=U.hw
  hws:=U.hws
  hξ:=U.hξ
  hdev:=U.hdev.trans h
  hclose:=U.hclose.trans h
  hOff:=U.hOff.trans h
  hOff0:=U.hOff0
  htan:=U.htan
  hρ:=U.hρ

theorem rigidity_eta_antitone {i j:ℕ} (h:i≤j):rigidityEta j≤rigidityEta i:=by
  unfold rigidityEta
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (Nat.add_le_add_right h 1))

theorem rigidity_make_separated_data_off {r s t:ℕ} {η:ℝ} (U:RigidityBadDatum r s t η)
    (hOff:‖rigidityOff U.X‖≤1/2):Nonempty (RigiditySeparatedData r s t η U):=by
  obtain ⟨P,a,hP,hP1,ha,ha1,hsq,hxeq⟩:=rigidity_normalized_split r U.X U.hx U.hx1 hOff
  obtain ⟨ζ,hζ,hzg,hz1,hinner⟩:=rigidity_phase_align_dual r s t U.X U.Y U.Z U.hz U.hz1 U.hvol
  refine ⟨⟨P,ζ • rigidityDual U.Z,a,ζ,hζ,rfl,hP,hP1,hzg,hz1,ha,ha1,hsq,hxeq,?_⟩⟩
  rw [←hxeq,hinner,Complex.ofReal_re]
  apply le_of_sq_le_sq _ (maxVolume_nonneg (by omega) (by omega) (by omega))
  rw [Real.sq_sqrt (yang_pos _ _ _).le]
  exact maxVolume_yang_lower r s t

theorem rigidity_s_inv_limit (r s t:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i):
    Tendsto (fun i=>1/(s i:ℝ)) atTop (𝓝 0):=by
  apply squeeze_zero (fun i=>by positivity) _ rigidity_eta_tendsto
  intro i
  unfold rigidityEta
  have Hi:=H i
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (show i+1≤s i by omega))

end YangEvenCuts
