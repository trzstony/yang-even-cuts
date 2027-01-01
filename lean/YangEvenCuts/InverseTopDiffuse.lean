import YangEvenCuts.InverseDiffuseNumeric
import YangEvenCuts.InverseBernoulliWindow
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseTop_diffuse (a b c r s:ℝ) (p:Fin n→ℝ) (x:PlaneFock n)
    (hn:‖x‖=1) (hn0:0<n) (hr:1≤r) (hrs:r≤s) (hratio:a/b=r/s)
    (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:∀ i,0≤p i∧p i≤1)
    (hx:∀ S:Finset (Fin (2*n)),¬(r≤(S.card:ℝ)∧(S.card:ℝ)≤3*r)→x S=0)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/10000)
    (hnear:1-ε≤(inverseL (fractionU a b c) (fractionU₂ b a c) (inversePairedProduct p) x)^2):
    let z:=fun i:Fin n=>inverseProductZ a b c (p i)
    let T:=∑ i:Fin n,(z i)^2
    (∀ i,0≤z i) ∧ r/4≤T ∧ T≤13832*r ∧
    r*s*(∑ i:Fin n,((z i)^2/T-1/(n:ℝ))^2)≤64*500000000^2*(ε/(1-ε)) ∧
    ∃ ζ:ℂ,‖ζ‖=1 ∧ ‖x-ζ • inversePairedProduct (fun i=>inverseTopProbability (z i))‖^2≤26*ε:=by
  let z:=fun i:Fin n=>inverseProductZ a b c (p i)
  let T:=∑ i:Fin n,(z i)^2
  let μ:=∑ i:Fin n,inverseTopProbability (z i)
  obtain ⟨htop,hgap,hlog⟩:=inverseProduct_actual_gap a b c p x hn ha hab hbc hs hp ε hε (by linarith) hnear
  have hD:=inverseProduct_D_pos a b c p ha hab hbc hs ε hε hε1 hlog
  have hZ (i:Fin n):=inverseProductZ_bounds a b c (p i) ha hab hbc hs (hp i).1 (hp i).2 (hD i)
  have hz0:∀ i,0≤z i:=fun i=>(hZ i).1
  have he (i:Fin n):(z i)^2≤1728:=by
    have h1:a/b≤1:=(div_le_one (ha.trans_le hab)).2 hab
    have H: (z i)^2≤1728*(a/b):=(hZ i).2.1
    linarith
  obtain ⟨ζ,hζ,hclose⟩:=inverseProduct_top_recovery a b c p x hn ha hab hbc hs hp ε hε hε1 hnear
  have hmass:=inverseBernoulli_window_of_close r (fun i=>inverseTopProbability (z i)) (fun i=>inverseTopProbability_bounds _) x ζ hζ hx (26*ε) hclose
  have hmass':1/2≤∑ I∈inverseBernoulliWindow r n,inverseBernoulliMass (fun i=>inverseTopProbability (z i)) I:=by linarith
  obtain ⟨hμlo,hμhi⟩:=inverseBernoulli_mean_comparable r hr (fun i=>inverseTopProbability (z i)) (fun i=>inverseTopProbability_bounds _) hmass'
  obtain ⟨hμT,hTμ⟩:=inverseTopProbability_total z he
  change r/4≤μ at hμlo
  change μ≤8*r at hμhi
  change μ≤T at hμT
  change T≤1729*μ at hTμ
  have hTlo:r/4≤T:=hμlo.trans hμT
  have hThi:T≤13832*r:=by linarith
  have hdev (i:Fin n):|(z i)^2-a/(1-a)|≤500000000*(r/s)*|p i-b|:=by rw [←hratio]; exact (hZ i).2.2
  rw [hratio] at hlog
  have hdiff:=inverse_diffuse_numeric r s hr hrs hn0 p (fun i=>(z i)^2) b (a/(1-a)) (ε/(1-ε))
    (div_nonneg hε (by linarith)) hTlo hdev hlog
  exact ⟨hz0,hTlo,hThi,hdiff,ζ,hζ,hclose⟩

end YangEvenCuts
