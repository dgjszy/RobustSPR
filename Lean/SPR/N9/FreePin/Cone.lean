import SPR.N9.FreePin.Roots

/-!
# Three scalar bounds on a single gain
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def demand (t : ℝ) := C.price.eval t * C.Q t

def allowed (g : ℝ) : Prop := 0 ≤ g ∧ C.toll C.a ≤ g*C.demand C.a ∧
    C.toll C.v ≤ g*C.demand C.v ∧ C.toll C.y ≤ g*C.demand C.y

theorem trial_bid (g t : ℝ) :
    C.bid (C.trial g) t = C.toll t - g*C.demand t := by
  rw [bid,C.trial_eval,demand,Q]
  ring

theorem feasible {g : ℝ} (h : C.allowed g) : C.Tests (C.trial g) := by
  obtain ⟨hg,ha,hv,hy⟩ := h
  have lo (t : ℝ) (hl : C.α < t) (hu : t < C.π) : 0 ≤ (C.trial g).eval t := by
    rw [C.trial_eval]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hg) (C.price_low hl hu).le
  have hi (t : ℝ) (hl : C.γ < t) : (C.trial g).eval t ≤ 0 := by
    rw [C.trial_eval]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) (C.price_high hl).le
  refine C.sign_test ?_ ?_ ?_ ?_ (lo _ C.αz (C.za.trans (C.aη.trans C.ηπ)))
    (lo _ (C.αz.trans (C.za.trans C.aη)) C.ηπ) ?_ ?_ ?_ ?_ ?_
    (hi _ C.γN) (hi _ (C.γN.trans C.Nδ)) ?_ ?_ ?_
  · unfold trial price line
    compute_degree!
  all_goals first
    | rw [C.trial_bid]; exact sub_nonpos.mpr (by assumption)
    | simp [C.trial_eval,C.price_eval]

theorem one_way {g b t : ℝ} (h : C.allowed g) (h₁ : C.π < b)
    (h₂ : b < t) (h₃ : C.s < t) (h₄ : t < C.K) (hb : g*C.demand b < C.toll b) :
    g*C.demand t ≤ C.toll t := by
  have he := (C.feasible h).persist h₁ h₂ h₃ h₄
  simp only [trial_bid,sub_pos,sub_nonneg] at he
  exact he hb

theorem ceiling {g b : ℝ} (h : C.allowed g)
    (h₁ : C.π < b) (h₂ : b < C.u) (hu : C.toll C.u ≤ g*C.demand C.u) :
    C.toll b ≤ g*C.demand b := by
  have he := (C.feasible h).at_u h₁ h₂
  simp only [trial_bid,sub_nonpos] at he
  exact he hu

end
end SPR.N9.FreePin.Layout
