import SPR.N9.LowJet.Low

/-!
# Positive scales for the cleared price difference
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

def E := P.p ^ 2 + 2 * P.p + P.x
def J := (P.p + P.x) * (P.p + 1)
def H := 1 + P.x + P.x ^ 2
def F := P.p * P.J + P.E * P.T
def S (r : ℝ) := P.p * (P.H + P.x ^ 3) + P.x * r * P.H
def A := P.E * (P.p + 1) * P.p * (1 - P.x) * (P.p + P.L)

theorem Ep : 0 < P.E := by unfold E; have := P.pp; have := P.xp; positivity
theorem Jp : 0 < P.J := mul_pos (add_pos P.pp P.xp) (add_pos P.pp one_pos)
theorem Hp : 0 < P.H := add_pos (add_pos one_pos P.xp) (pow_pos P.xp 2)
theorem Fp : 0 < P.F := add_pos (mul_pos P.pp P.Jp) (mul_pos P.Ep P.Tp)

theorem lam_x : P.lam * (P.p + P.x) = P.p * (1 - P.x) := by
  have he := congrArg (fun y => P.x * y) P.lam_eq
  dsimp at he
  linarith only [he,congrArg (fun y => (P.lam - 1) * y) P.xq]

theorem eta_x : P.η * P.J = P.E := by
  rw [η,J,add_comm P.p 1,mul_comm (P.p + P.x),← mul_assoc,
    div_mul_cancel₀ _ (add_pos one_pos P.pp).ne',E]
  linarith only [P.lam_x]

theorem gain_x : P.G * (P.p + P.x) ^ 2 = P.E * P.x := by
  rw [G, div_mul_eq_mul_div,div_eq_iff (add_pos one_pos P.qp).ne']
  have he : (1 + P.p + P.lam) * (P.p + P.x) = P.E := by
    unfold E
    linarith only [P.lam_x]
  rw [sq,← mul_assoc,he,mul_assoc,show P.x * (1 + P.q) = P.p + P.x by
    linarith only [P.xq]]

theorem reach_x : 0 < 1 - P.x ^ 3 :=
  sub_pos.mpr (pow_lt_one₀ P.xp.le P.x1 (by decide))

theorem price_x (r : ℝ) : (P.limit (P.x ^ 3) + r) * (P.x * P.H) = P.S r := by
  rw [limit,add_mul,add_mul,div_mul_eq_mul_div]
  have he : (P.q - P.p) * (P.x * P.H) / (1 - P.x ^ 3) = P.p := by
    rw [div_eq_iff P.reach_x.ne',← mul_assoc,sub_mul,mul_comm P.q,P.xq,H]
    ring
  rw [he,S,H]
  ring

theorem price_gain (r : ℝ) :
    P.G * (P.limit (P.x ^ 3) + r) * (P.p + P.x) ^ 2 * P.H = P.E * P.S r := by
  rw [mul_right_comm P.G,P.gain_x,← P.price_x r]
  ring
end
end SPR.N9.Plane.Data
