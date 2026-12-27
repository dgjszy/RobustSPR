import SPR.N9.Minor.Plot
import SPR.N9.Minor.Shift
import SPR.N9.Minor.Budget

/-!
# Exact lower bounds from the other three odd roots
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

def M (t : ℝ) := (L.B - t) * (L.N - t) * (L.o - t)

theorem Mf : 0 < L.M L.f :=
  mul_pos (mul_pos (sub_pos.mpr L.fB) (sub_pos.mpr L.fN)) (sub_pos.mpr L.fo)

theorem lower (t : ℝ) : L.W.eval t = L.H₁.eval t + (t - L.η) * L.M t := by
  rw [W,Data.W,eval_sub,L.ok.edge_eval true false,L.monic]
  change L.H₁.eval t - 1 * ((t - L.η) * (t - L.B) * (t - L.N) * (t - L.o)) = _
  unfold M
  ring

theorem at_v : L.W.eval L.v < (L.v - L.η) * L.M L.v := by
  rw [L.lower]
  exact add_lt_of_neg_left _ (L.ok.second true true (L.ξu.trans L.uv) L.vA)

theorem at_f : (L.f - L.η) * L.M L.f < L.W.eval L.f := by
  rw [L.lower]
  exact lt_add_of_pos_left _ (L.ok.third true true L.Af (L.fw.trans L.wN₁))

theorem steep {u r : ℝ} (h : L.f < u) (k : u < r) :
    r - L.v < (1 + L.site.e * (1 / (u - L.f))) * (r - L.f) := by
  have hp := sub_pos.mpr h
  change r - L.v < (1 + (L.f - L.v) * (1 / (u - L.f))) * (r - L.f)
  field_simp
  linarith only [mul_pos (sub_pos.mpr L.vf) (sub_pos.mpr k)]

theorem Mv : L.M L.v < L.site.factor * L.M L.f := by
  have h₁ := L.steep L.fg L.gB
  have h₂ := L.steep L.fw L.wN
  have h₃ := L.steep (L.fw.trans L.wq) L.qo
  have ha := sub_pos.mpr (L.vf.trans L.fB)
  have hb := sub_pos.mpr (L.vf.trans L.fN)
  have hc := sub_pos.mpr (L.vf.trans L.fo)
  have h₄ := mul_lt_mul_of_pos_left h₂ ha
  have h₅ := mul_lt_mul_of_pos_right h₁ (hb.trans h₂)
  have h₆ := (mul_lt_mul_of_pos_left h₃ (mul_pos ha hb)).trans
    (mul_lt_mul_of_pos_right (h₄.trans h₅) (hc.trans h₃))
  simp only [M,Site.factor,edge,Cross.Cone.N,Nat.cast_one]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (1 + L.site.e * L.site.x)]
  exact h₆

theorem Mfar : L.o - L.v < L.site.x * L.site.y * (1 + L.site.e * L.site.z) * L.M L.f := by
  have hh : ∀ u r : ℝ, L.f < u → u < r → 1 < 1 / (u - L.f) * (r - L.f) := by
    intro u r hu hr
    rw [one_div,inv_mul_eq_div]
    exact (one_lt_div (sub_pos.mpr hu)).mpr (sub_lt_sub_right hr _)
  have h₁ : 1 < L.site.x * (L.B - L.f) := hh _ _ L.fg L.gB
  have h₂ : 1 < L.site.y * (L.N - L.f) := hh _ _ L.fw L.wN
  have h₃ : L.o - L.v < (1 + L.site.e * L.site.z) * (L.o - L.f) :=
    L.steep (L.fw.trans L.wq) L.qo
  rw [M,mul_mul_mul_comm,mul_mul_mul_comm L.site.x]
  exact h₃.trans (lt_mul_of_one_lt_left
    ((sub_pos.mpr (L.vf.trans L.fo)).trans h₃) (one_lt_mul_of_lt_of_le h₁ h₂.le))
end Frame

end
end SPR.N9.Minor

