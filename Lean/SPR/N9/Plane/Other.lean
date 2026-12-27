import SPR.N9.Plane.Slopes

/-!
# Lower the second secant along its exact interpolation segment
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def wave (x : ℝ) := (1 - P.ρ * x) ^ 2 * (1 - P.ρ ^ 2 * x) / (1 - x) ^ 5
def rising (Z : ℝ) (f : ℝ → ℝ) :=
  0 < (P.t - P.b) * ((Z + P.t) * f P.t - (Z + P.b) * f P.b)

theorem falling_inv {f : ℝ → ℝ} (hb : 0 < f P.b) (ht : 0 < f P.t)
    (h : P.falls (fun x => 1 / ((P.z + x) * f x))) : P.rising P.z f := by
  have hb' := mul_pos (add_pos P.zp P.bp) hb
  have ht' := mul_pos (add_pos P.zp P.tp) ht
  unfold falls at h
  rw [div_sub_div _ _ ht'.ne' hb'.ne',← mul_div_assoc,
    div_lt_iff₀ (mul_pos ht' hb'), zero_mul] at h
  unfold rising
  linarith only [h]

theorem lower_rise {f : ℝ → ℝ} (ht : 0 < f P.t)
    (h : P.rising P.z f) {Z : ℝ} (hz : Z < P.z) (hb : 0 ≤ Z + P.b) : P.rising Z f := by
  apply pos_of_mul_pos_right _ (add_pos P.zp P.bp).le
  have he := mul_nonneg hb h.le
  have hh := mul_pos (mul_pos (sub_pos.mpr hz)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr P.bt.symm))) ht
  linarith only [he,hh]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem wave_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < P.wave x :=
  div_pos (mul_pos (pow_pos (single hx hx' g.rho1.le) 2)
    (single hx hx' (g.rho_k.trans P.k1).le)) (pow_pos (sub_pos.mpr hx') 5)

theorem at_wave {x : ℝ} (hx : 0 < x) (hx' : x < P.h) :
    P.u₂ 1 x = 1 / ((P.z + x) * ((P.h - x) * P.wave x)) := by
  have hh := hx'.trans P.h1
  have hf := single hx hh g.rho1.le
  have hi := single hx hh (g.rho_k.trans P.k1).le
  have ht := sub_pos.mpr hx'
  have hj := sub_pos.mpr hh
  have hz := add_pos P.zp hx
  simp only [u₂,R,wave,one_pow,one_mul]
  field_simp

theorem wave_rise {Z : ℝ} (hz : Z < P.z) (hb : 0 ≤ Z + P.b) :
    P.rising Z (fun x => (P.h - x) * P.wave x) := by
  have ht := mul_pos (sub_pos.mpr P.th) (g.wave_pos P.tp P.t1)
  apply P.lower_rise ht _ hz hb
  apply P.falling_inv (f := fun x => (P.h - x) * P.wave x)
    (mul_pos (sub_pos.mpr P.bh) (g.wave_pos P.bp P.b1)) ht
  have he := g.slope₂ P.at_one
  rw [falls,g.at_wave P.tp P.th,g.at_wave P.bp P.bh] at he
  exact he
end Tests
end Data

end
end SPR.N9.Plane
