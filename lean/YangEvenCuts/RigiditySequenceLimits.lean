import YangEvenCuts.RigidityBadSequence
namespace YangEvenCuts
open Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

noncomputable def rigidityEta (i:ℕ):ℝ:=1/((i:ℝ)+1)

noncomputable def RigidityBadDatum.d {r s t:ℕ} {η:ℝ} (u:RigidityBadDatum r s t η):ℝ:=
  Real.sqrt (subsetDeviation Finset.univ (1/((r+s+t:ℕ):ℝ)) u.w)

theorem rigidity_eta_tendsto:Tendsto rigidityEta atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat

theorem rigidity_datum_diffuse {r s t:ℕ} {η:ℝ} (u:RigidityBadDatum r s t η):
    0≤u.d ∧ (r:ℝ)*u.d≤Real.sqrt η:=by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  have hη:0≤η:=(mul_nonneg (sq_nonneg (r:ℝ)) (show 0≤subsetDeviation Finset.univ (1/((r+s+t:ℕ):ℝ)) u.w from Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans u.hdev
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  unfold RigidityBadDatum.d
  rw [mul_pow,Real.sq_sqrt (show 0≤subsetDeviation Finset.univ (1/((r+s+t:ℕ):ℝ)) u.w from Finset.sum_nonneg (fun _ _=>sq_nonneg _)),Real.sq_sqrt hη]
  exact u.hdev

theorem rigidity_seq_diffuse (r s t:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i)
    (U:(i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (rigidityEta i)):
    Tendsto (fun i=>(r i:ℝ)*(U i).d) atTop (𝓝 0) ∧
    Tendsto (fun i=>(U i).d) atTop (𝓝 0) ∧
    Tendsto (fun i=>‖rigidityOff (U i).X‖) atTop (𝓝 0) ∧
    Tendsto (fun i=>1/(((r i+s i+t i:ℕ):ℝ)-1)) atTop (𝓝 0):=by
  have hS:Tendsto (fun i=>Real.sqrt (rigidityEta i)) atTop (𝓝 0):=by simpa only [Real.sqrt_zero] using rigidity_eta_tendsto.sqrt
  have hRD:Tendsto (fun i=>(r i:ℝ)*(U i).d) atTop (𝓝 0):=
    squeeze_zero (fun i=>mul_nonneg (Nat.cast_nonneg _) (rigidity_datum_diffuse (U i)).1) (fun i=>(rigidity_datum_diffuse (U i)).2) hS
  have hD:Tendsto (fun i=>(U i).d) atTop (𝓝 0):=by
    apply squeeze_zero (fun i=>(rigidity_datum_diffuse (U i)).1) _ hRD
    intro i
    exact le_mul_of_one_le_left (rigidity_datum_diffuse (U i)).1 (by exact_mod_cast (show 1≤r i by have H':=H i; omega))
  have hOff:Tendsto (fun i=>‖rigidityOff (U i).X‖) atTop (𝓝 0):=
    squeeze_zero (fun _=>norm_nonneg _) (fun i=>(U i).hOff) rigidity_eta_tendsto
  have hinv:Tendsto (fun i=>1/(((r i+s i+t i:ℕ):ℝ)-1)) atTop (𝓝 0):=by
    apply squeeze_zero _ _ rigidity_eta_tendsto
    · intro i
      have Hi:=H i
      have H1:((i:ℝ)+2)≤((r i+s i+t i:ℕ):ℝ):=by exact_mod_cast (show i+2≤r i+s i+t i by omega)
      positivity [show 0≤((r i+s i+t i:ℕ):ℝ)-1 by linarith]
    · intro i
      unfold rigidityEta
      have Hi:=H i
      have H1:((i:ℝ)+2)≤((r i+s i+t i:ℕ):ℝ):=by exact_mod_cast (show i+2≤r i+s i+t i by omega)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact ⟨hRD,hD,hOff,hinv⟩

theorem rigidity_nonnegative_ratio_limit (lam:ℕ→ℝ) (h0:∀ i,0≤lam i)
    (H:∀ δ:ℝ,0<δ→¬∃ᶠ i in atTop,δ≤lam i):Tendsto lam atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H':∀ᶠ i in atTop,¬ε≤lam i:=not_frequently.mp (H ε hε)
  filter_upwards [H'] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h0 i)]
  exact lt_of_not_ge hi

end YangEvenCuts
