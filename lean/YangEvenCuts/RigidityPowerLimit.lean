import YangEvenCuts.RigiditySequenceLimits
namespace YangEvenCuts
open Filter Topology
open scoped BigOperators
set_option maxHeartbeats 900000

theorem rigidity_fixed_power_limit (r s t j:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i)
    (U:(i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (rigidityEta i)) (K:ℕ)
    (hj:∀ᶠ i in atTop,j i≤K*r i ∧ j i≤r i+s i+t i):
    let v:=fun i=>inversePairForm (fun k=>Real.sqrt ((U i).w k))
    (∀ᶠ i in atTop,0<normSq (twoPower (v i) (j i))∧subsetFlat (r i+s i+t i) (j i)/2≤subsetElem Finset.univ (U i).w (j i)∧
      1-2*Real.exp 2*((j i:ℝ)*(U i).d)^2≤stringC (v i) (j i)∧stringC (v i) (j i)≤1∧
      |1/stringC (v i) (j i)-1|≤4*Real.exp 2*((j i:ℝ)*(U i).d)^2) ∧
    Tendsto (fun i=>|1/stringC (v i) (j i)-1|) atTop (𝓝 0):=by
  dsimp only
  let v:=fun i=>inversePairForm (fun k=>Real.sqrt ((U i).w k))
  let p:=fun i:ℕ=>(j i:ℝ)*(U i).d
  have hrD: Tendsto (fun i=>(r i:ℝ)*(U i).d) atTop (𝓝 0):=(rigidity_seq_diffuse r s t H U).1
  have hK:Tendsto (fun i=>(K:ℝ)*((r i:ℝ)*(U i).d)) atTop (𝓝 0):=by simpa using hrD.const_mul (K:ℝ)
  have hp:Tendsto p atTop (𝓝 0):=by
    apply squeeze_zero' _ _ hK
    · exact Eventually.of_forall (fun i=>mul_nonneg (Nat.cast_nonneg _) (rigidity_datum_diffuse (U i)).1)
    · filter_upwards [hj] with i hi
      have Hi: (j i:ℝ) ≤(K:ℝ)*(r i:ℝ):=by exact_mod_cast hi.1
      change (j i:ℝ)*(U i).d≤_
      nlinarith only [mul_le_mul_of_nonneg_right Hi (rigidity_datum_diffuse (U i)).1]
  have hpε:Tendsto (fun i=>2*Real.exp 2*(p i)^2) atTop (𝓝 0):=by simpa using (hp.pow 2).const_mul (2*Real.exp 2)
  have Hfin:∀ᶠ i in atTop,0<normSq (twoPower (v i) (j i))∧
      subsetFlat (r i+s i+t i) (j i)/2≤subsetElem Finset.univ (U i).w (j i)∧
      1-2*Real.exp 2*(p i)^2≤stringC (v i) (j i)∧stringC (v i) (j i)≤1∧
      |1/stringC (v i) (j i)-1|≤4*Real.exp 2*(p i)^2:=by
    filter_upwards [hj,hpε.eventually_le_const (by norm_num:(0:ℝ)<1/2)] with i hi hε
    let u:=U i
    have hi':=H i
    have hd2:u.d^2=subsetDeviation Finset.univ (1/((r i+s i+t i:ℕ):ℝ)) u.w:=by
      unfold RigidityBadDatum.d
      exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    have Hdiff:2*Real.exp 2*(j i:ℝ)^2*subsetDeviation Finset.univ (1/((r i+s i+t i:ℕ):ℝ)) u.w≤2*Real.exp 2*(p i)^2:=by
      rw [←hd2]; unfold p; rw [mul_pow]; ring_nf; exact le_rfl
    obtain ⟨hp0,hp1,hp2,hp3,hp4⟩:=rigidity_stringC_diffuse (j i) (by omega) hi.2 u.w u.hw u.hws (2*Real.exp 2*(p i)^2) (by positivity) hε Hdiff
    exact ⟨hp0,hp1,hp2,hp3,hp4.trans_eq (by ring)⟩
  refine ⟨Hfin,?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun i=>abs_nonneg _)) (Hfin.mono fun i h=>h.2.2.2.2)
  simpa using (hp.pow 2).const_mul (4*Real.exp 2)

end YangEvenCuts
