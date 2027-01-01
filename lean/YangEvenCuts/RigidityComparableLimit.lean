import YangEvenCuts.RigidityComparableEndpoint
import YangEvenCuts.RigiditySeparatedLimit
namespace YangEvenCuts
open Filter Topology
set_option maxHeartbeats 900000

noncomputable def rigidityGamma:ℝ:=Real.sqrt ((1+max (Real.exp (1/2)/2) (3/4))/2)

theorem rigidityGamma_bounds:0≤rigidityGamma ∧ rigidityGamma<1 ∧
    max (Real.exp (1/2)/2) (3/4)<rigidityGamma^2:=by
  have he:Real.exp (1/2:ℝ)<2:=by
    have H:Real.exp (1/2:ℝ)^2=Real.exp 1:=by rw [pow_two,←Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2:ℝ)]
  have hmax:max (Real.exp (1/2)/2) (3/4)<1:=max_lt (by linarith) (by norm_num)
  have hmax0:0≤max (Real.exp (1/2)/2) (3/4):=(by norm_num:(0:ℝ)≤3/4).trans (le_max_right _ _)
  unfold rigidityGamma
  refine ⟨Real.sqrt_nonneg _,?_,?_⟩
  · have H:=Real.sq_sqrt (show 0≤(1+max (Real.exp (1/2)/2) (3/4))/2 by linarith)
    nlinarith [Real.sqrt_nonneg ((1+max (Real.exp (1/2)/2) (3/4))/2)]
  · rw [Real.sq_sqrt (by linarith)]
    linarith

theorem rigidity_comparable_deflate_limit (ν α ε:ℕ→ℝ)
    (hν:Tendsto ν atTop (𝓝 0)) (hα:Tendsto α atTop (𝓝 0)) (hε:Tendsto ε atTop (𝓝 0)):
    ∀ᶠ i in atTop,
      max (((1+α i)*(Real.exp (1/2+3*ν i/2)/2+ε i))/(1-ε i)^2)
        ((3/4:ℝ)*(1+α i))≤rigidityGamma^2:=by
  let f:=fun i:ℕ=>((1+α i)*(Real.exp (1/2+3*ν i/2)/2+ε i))/(1-ε i)^2
  let g:=fun i:ℕ=>(3/4:ℝ)*(1+α i)
  have ha:Tendsto (fun i=>1+α i) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hα
  have hv:Tendsto (fun i=>(1/2:ℝ)+3*ν i/2) atTop (𝓝 (1/2)):=by
    simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).add ((hν.const_mul 3).div_const 2)
  have hv':Tendsto (fun i=>Real.exp (1/2+3*ν i/2)/2+ε i) atTop (𝓝 (Real.exp (1/2)/2)):=by
    have hvE:Tendsto (fun i=>Real.exp (1/2+3*ν i/2)) atTop (𝓝 (Real.exp (1/2))):=(Real.continuous_exp.tendsto _).comp hv
    simpa using (hvE.div_const 2).add hε
  have hd:Tendsto (fun i=>(1-ε i)^2) atTop (𝓝 1):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub hε).pow 2
  have hf:Tendsto f atTop (𝓝 (Real.exp (1/2)/2)):=by simpa [f,Pi.div_def] using (ha.mul hv').div hd (by norm_num)
  have hg:Tendsto g atTop (𝓝 (3/4)):=by simpa [g] using ha.const_mul (3/4)
  have hG:=rigidityGamma_bounds.2.2
  have h1:Real.exp (1/2)/2<rigidityGamma^2:=(le_max_left _ _).trans_lt hG
  have h2:(3/4:ℝ)<rigidityGamma^2:=(le_max_right _ _).trans_lt hG
  filter_upwards [hf.eventually_le_const h1,hg.eventually_le_const h2] with i hi hj
  exact max_le hi hj

theorem rigidity_comparable_errors_limit (ν α η e:ℕ→ℝ)
    (hν:Tendsto ν atTop (𝓝 0)) (hα:Tendsto α atTop (𝓝 0))
    (hη:Tendsto η atTop (𝓝 0)) (he:Tendsto e atTop (𝓝 0))
    (δ:ℝ) (hδ:0<δ):
    ∀ᶠ i in atTop,
      Real.sqrt (ν i+2*η i+η i^2)+Real.sqrt (α i)+2*e i≤((1-rigidityGamma)*δ/16)/16 ∧
      e i≤((1-rigidityGamma)*δ/16)/32:=by
  have hβ:0<(1-rigidityGamma)*δ/16:=by positivity [sub_pos.mpr rigidityGamma_bounds.2.1]
  have hT:Tendsto (fun i=>ν i+2*η i+η i^2) atTop (𝓝 0):=by
    simpa using (hν.add (hη.const_mul 2)).add (hη.pow 2)
  have hT':Tendsto (fun i=>Real.sqrt (ν i+2*η i+η i^2)+Real.sqrt (α i)+2*e i) atTop (𝓝 0):=by
    simpa [Real.sqrt_zero] using (hT.sqrt.add hα.sqrt).add (he.const_mul 2)
  exact (hT'.eventually_le_const (by positivity :0<((1-rigidityGamma)*δ/16)/16)).and
    (he.eventually_le_const (by positivity :0<((1-rigidityGamma)*δ/16)/32))

end YangEvenCuts
