import SPR.N9.Minor.Order

/-!
# The physical distances and the middle pair of unused weak roots
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

open Cross.Cone

def site : Site :=
  ⟨1 / (L.g - L.f),1 / (L.w - L.f),1 / (L.q - L.f),L.f - L.v,
    one_div_lt_one_div_of_lt (sub_pos.mpr L.fg) (sub_lt_sub_right L.gw _),
    one_div_lt_one_div_of_lt (sub_pos.mpr L.fw) (sub_lt_sub_right L.wq _),
    one_div_pos.mpr (sub_pos.mpr (L.fw.trans L.wq)),sub_pos.mpr L.vf⟩

theorem Feq : L.site.F = L.f - L.b := by
  change 1 + (L.f - L.v) = _
  rw [L.bv]
  ring

theorem shiftF : L.b + L.site.F = L.f := by rw [L.Feq]; ring

def wts : ℕ → ℝ
  | 0 => (L.w - L.f) ^ 2
  | 1 => (L.w - L.f) * ((L.j - L.w) + (L.z - L.w))
  | _ => (L.j - L.w) * (L.z - L.w)

theorem wts_pos (i : ℕ) : 0 < L.wts i := by
  have ha := sub_pos.mpr L.fw
  have hb := sub_pos.mpr L.wj
  have hc := sub_pos.mpr L.wz
  match i with
  | 0 => exact pow_pos ha _
  | 1 => exact mul_pos ha (add_pos hb hc)
  | _ + 2 => exact mul_pos hb hc

def amp := ((L.g - L.f) * (L.w - L.f) * (L.q - L.f)) ^ 2

def tail (u : ℝ) := ((L.g - u) * (L.w - u) * (L.q - u)) ^ 2

theorem tail_pos {u : ℝ} (hu : u < L.g) : 0 < L.tail u :=
  pow_pos (mul_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hu.trans L.gw)))
    (sub_pos.mpr (hu.trans (L.gw.trans L.wq)))) _

theorem amp_pos : 0 < L.amp := L.tail_pos L.fg

theorem piece {u : ℝ} (hu : L.f < u) (t : ℝ) :
    (u - L.f) * (1 + (L.site.F - t) * (1 / (u - L.f))) = u - (L.b + t) := by
  have hh := sub_pos.mpr hu
  rw [L.Feq]
  field_simp
  ring

theorem multi (t : ℝ) : L.site.multiplier L.wts (L.site.F - t) =
    (L.j - (L.b + t)) * (L.z - (L.b + t)) := by
  let r := 1 + (L.site.F - t) * L.site.y
  have hy : (L.w - L.f) * r = L.w - (L.b + t) := L.piece L.fw t
  change (L.w - L.f) ^ 2 * r ^ 2 + (L.w - L.f) * ((L.j - L.w) + (L.z - L.w)) * r+
    (L.j - L.w) * (L.z - L.w) = _
  rw [← mul_pow,hy,mul_right_comm (L.w - L.f) _ r,hy]
  ring

theorem tail_eq (t : ℝ) : L.amp * L.site.pole 2 (L.site.F - t) = L.tail (L.b + t) := by
  simp only [amp,Site.pole,dens,Cross.Cone.N,Nat.cast_one,tail,← mul_pow]
  congr 1
  rw [mul_mul_mul_comm, mul_mul_mul_comm (L.g - L.f)]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (L.piece L.fg t) (L.piece L.fw t))
    (L.piece (L.fw.trans L.wq) t)
end Frame

end
end SPR.N9.Minor

