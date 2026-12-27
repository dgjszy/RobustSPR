import SPR.N8.Lane33.Common
import SPR.N8.Lane33.Ticket

/-!
# Constructing the ordinary rows from the two endpoint prices
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene

variable (B : Scene)

def input (q : Kind) := data q B.z B.D B.t B.u B.m

namespace Valid

variable {B} (H : B.Valid)

include H

theorem cost_le {a b : ℝ} (hb : 0 < b) (h : a / b ≤ B.minimum) :
    B.C * a ≤ B.price * (B.z * (B.δ * b)) := by
  have hz := H.zp
  have hd := H.δp
  have hp := H.cp
  rw [price_eq]
  field_simp
  exact (div_le_iff₀ hb).mp h

private theorem basic {r : Input ℝ} {a b : ℝ}
    (hz : r.z = B.z) (hd : r.D = B.D) (ht : r.t = B.t) (hu : r.u = B.u)
    (he : r.b = 1) (hf : r.F = B.E) (hx : r.X = B.C * a) (hm : r.M = B.δ * b)
    (h₀ : r.A₀ = r.X * (r.z + r.L) - r.M * r.z)
    (hb : 0 < b) (hc : a / b ≤ B.minimum)
    (hp : B.z * B.δ < B.C * (a / b) * (B.z + B.L)) : Ticket B r := by
  refine ⟨H, hz, hd, ht, hu, he.trans_gt one_pos, by rw [he, one_mul, hf],
    hm.trans_gt (mul_pos H.δp hb), ?_, h₀.le, ?_⟩
  · rw [h₀, hx, hm, hz, Input.L, hd, ht, sub_pos]
    have h := mul_lt_mul_of_pos_right hp hb
    rw [mul_right_comm _ (B.z + B.L), mul_assoc B.C, div_mul_cancel₀ _ hb.ne'] at h
    unfold L at h
    linarith only [h]
  · rw [hx, hm, hz]
    exact H.cost_le hb hc

theorem buildFirst (h : B.first ≤ B.second) : Ticket B (B.input .first) := by
  have he : B.n / 1 = B.minimum := by rw [minimum, min_eq_left h, div_one]; rfl
  refine H.basic rfl rfl rfl rfl rfl rfl (a := B.n) (b := 1) rfl ?_ ?_
    one_pos he.le (by rw [he]; exact H.room)
  · change 1 + (B.z + B.D) = _
    unfold δ n
    ring
  · dsimp only [input, data, Input.L]
    rw [add_assoc B.z B.D B.t]

theorem buildSecond (h : B.second ≤ B.first) : Ticket B (B.input .second) := by
  have he : B.a / B.b = B.minimum := by rw [minimum, min_eq_right h, H.eq_second]
  refine H.basic rfl rfl rfl rfl rfl rfl (a := B.a) (b := B.b) rfl ?_ ?_
    H.bpos he.le (by rw [he]; exact H.room)
  · change (1 + (B.z + B.D)) * B.b = _
    unfold δ n
    ring
  · dsimp only [input, data, Input.L]
    rw [add_assoc B.z B.D B.t]

theorem buildCommon (hz : 7 / 4 ≤ B.z) :
    Ticket B (B.input .common) ∧ Ticket B (B.input .far) := by
  have he : B.C * B.n * B.f = B.C * (B.n * B.f) := mul_assoc _ _ _
  constructor
  all_goals
    refine H.basic rfl rfl rfl rfl rfl rfl (a := B.n * B.f) (b := B.farDen) he ?_ ?_
      H.denomPos H.lower (H.roomFar hz)
    · change (1 + (B.z + B.D)) * B.farDen = _
      unfold δ n
      ring
    · dsimp only [input, data, Input.L]
      rw [add_assoc B.z B.D B.t]

end Valid
end Scene

end
end SPR.N8.Lane33
