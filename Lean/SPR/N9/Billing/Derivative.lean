import SPR.N9.Billing.Mix

/-!
# Differentiating the common positive mixture
-/

namespace SPR.N9.Billing

noncomputable section


open SPR.N8.Fourth (Rate)
open Filter Topology

def hat (x y : ℝ) := y / (1 - x * y)
def pairFactor (x y z : ℝ) := 1 / ((1 - x * y) * (1 - x * z))

theorem good {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : y ≤ 1) : 0 < 1 - x * y :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hx hy) hx')

theorem hat_mono {x y z : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : y < z) (hz : z ≤ 1) : hat x y < hat x z := by
  rw [hat,hat,div_lt_div_iff₀ (good hx hx' (hy.le.trans hz)) (good hx hx' hz)]
  linarith only [hy]

theorem oneRate {x y : ℝ} (hy : 0 < 1 - x * y) :
    Rate x (fun t ↦ 1 - t * y) (-hat x y) := by
  unfold Rate
  convert ((hasDerivAt_id' x).mul_const y).const_sub 1 using 1
  rw [hat,mul_neg,mul_div_cancel₀ _ hy.ne',one_mul]

namespace Site
variable (S : Site)

def rate (x : ℝ) := ∑ i, S.weight i / ((1 - x * S.σ i) * (1 - x * S.τ i)) *
    (hat x (S.σ i) + hat x (S.τ i))

def g (x : ℝ) := (S.m / (1 + x * S.p)* (S.p / (1 + x * S.p)) - S.rate x) / S.total x

theorem σV (i : I) : S.σ i < S.V := (S.σK i).trans_lt S.KV
theorem τV (i : I) : S.τ i < S.V := (S.τH i).trans_lt S.HV

theorem total_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : 0 < S.total x := by
  apply add_pos_of_pos_of_nonneg (div_pos S.mp (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hx S.pp.le)))
  exact Finset.sum_nonneg fun i _ ↦ (div_pos (S.weight_pos i) (mul_pos
    (good hx hx' ((S.σV i).trans S.V1).le) (good hx hx' ((S.τV i).trans S.V1).le))).le

theorem high_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : HasDerivAt S.high (S.rate x) x := by
  unfold high rate
  apply HasDerivAt.fun_sum (A := fun i t ↦ S.weight i / ((1 - t * S.σ i) * (1 - t * S.τ i)))
  intro i _
  have h₁ := good hx hx' ((S.σV i).trans S.V1).le
  have h₂ := good hx hx' ((S.τV i).trans S.V1).le
  have he := Quartet.divide (Rate.constant (S.weight i))
    ((oneRate h₁).mul (oneRate h₂)) (mul_pos h₁ h₂)
  rw [show (0:ℝ) - (-hat x (S.σ i) + -hat x (S.τ i)) =
    hat x (S.σ i) + hat x (S.τ i) by ring] at he
  exact he

theorem total_rate {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : Rate x S.total (-S.g x) := by
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx S.pp.le)
  have hr : Rate x (fun t ↦ 1 + t * S.p) (S.p / (1 + x * S.p)) := by
    unfold Rate
    rw [mul_div_cancel₀ _ hp.ne']
    simpa using ((hasDerivAt_id' x).mul_const S.p).const_add (1:ℝ)
  have hm := Quartet.divide (Rate.constant S.m) hr hp
  unfold Rate at hm ⊢
  rw [g,mul_neg,mul_div_cancel₀ _ (S.total_pos hx hx').ne']
  convert! hm.add (S.high_deriv hx hx') using 1
  ring

end Site

end
end SPR.N9.Billing

