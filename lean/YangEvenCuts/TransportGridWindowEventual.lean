import YangEvenCuts.TransportGrid
import YangEvenCuts.TransportWindowEventual
import YangEvenCuts.ConcentrationScale
namespace YangEvenCuts
theorem transport_grid_window_eventual :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (r s t : ℕ), N ≤ r → r ≤ s → s ≤ t →
      let n:=r+s+t
      let R:=particleR n r
      let S:=particleR n s
      let T:=particleR n t
      let K:=transportK r
      let W₁:=12*K*Real.sqrt R
      let W₂:=12*K*Real.sqrt S
      let W₃:=12*K*Real.sqrt T
      let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
      let m₁:ℤ:=⌊2*K*Real.sqrt R⌋
      let m₂:ℤ:=⌊2*K*Real.sqrt S⌋
      TransportGridWindow n r s t m₁ m₂ W₁ W₂ W₃ eps:=by
  obtain ⟨N,hN,h⟩:=transport_window_eventual
  let J:=⌈Real.exp 1⌉₊
  refine ⟨N+J+3,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let K:=transportK r
  let W₁:=12*K*Real.sqrt R
  let W₂:=12*K*Real.sqrt S
  let W₃:=12*K*Real.sqrt T
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let m₁:ℤ:=⌊2*K*Real.sqrt R⌋
  let m₂:ℤ:=⌊2*K*Real.sqrt S⌋
  have hr0:0<r:=by omega
  have hR:2*(r:ℝ)/3≤R:=(particleR_order hrs hst hr0).1
  have hRS:=particleR_order hrs hst hr0
  have hrS:2*(r:ℝ)/3≤S:=hR.trans hRS.2.1
  have hrT:2*(r:ℝ)/3≤T:=hrS.trans hRS.2.2
  have hwin₁:TransportWindowHyp R W₁ eps:=by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=h r (by omega) R hR
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hwin₂:TransportWindowHyp S W₂ eps:=by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=h r (by omega) S hrS
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hwin₃:TransportWindowHyp T W₃ eps:=by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=h r (by omega) T hrT
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hlog:1≤Real.log (r:ℝ):=by
    have hj:Real.exp 1≤(r:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show J≤r by omega))
    have hh:=Real.log_le_log (Real.exp_pos _) hj
    rwa [Real.log_exp] at hh
  have hK:20≤K:=by unfold K transportK; have :=Real.sqrt_le_sqrt hlog; rw [Real.sqrt_one] at this; linarith
  have hT:1≤Real.sqrt T:=by
    have hr':(3:ℝ)≤r:=by exact_mod_cast (show 3≤r by omega)
    have hT':1≤T:=by linarith
    simpa using Real.sqrt_le_sqrt hT'
  have hW3:2≤W₃:=by
    unfold W₃
    nlinarith only [mul_le_mul hK hT (by norm_num:0≤(1:ℝ)) (show 0≤K by linarith)]
  have hm1:(m₁:ℝ)≤W₁/6:=by unfold m₁ W₁; exact (Int.floor_le _).trans_eq (by ring)
  have hm2:(m₂:ℝ)≤W₂/6:=by unfold m₂ W₂; exact (Int.floor_le _).trans_eq (by ring)
  have hW13:W₁≤W₃:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hRS.2.1.trans hRS.2.2)) (by unfold K; positivity)
  have hW23:W₂≤W₃:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRS.2.2) (by unfold K; positivity)
  refine ⟨rfl,hr0,by omega,by omega,by omega,by omega,by omega,?_,?_,hwin₁,hwin₂,hwin₃,?_,?_,?_⟩
  · change 0 ≤ m₁; unfold m₁; exact Int.floor_nonneg.mpr (by positivity)
  · change 0 ≤ m₂; unfold m₂; exact Int.floor_nonneg.mpr (by positivity)
  · linarith [hwin₁.hW]
  · linarith [hwin₂.hW]
  · linarith
end YangEvenCuts
