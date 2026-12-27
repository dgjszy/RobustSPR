import SPR.N8.Twin.Near
import SPR.N8.Twin.Cross

/-!
# Normalizing the short distances by the two early poles
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Neighbour

variable {S Q : ℝ[X]} {P : Data S Q} (F : Neighbour P)

def part (x m t : ℝ) := (x-t)/(t-m)

theorem times {x m t : ℝ} (h : t < x) : part x m t * gap x t = 1 / (t - m) := by
  have := sub_pos.mpr h
  unfold part gap
  field_simp

theorem total {m u v x : ℝ} (hu : m < u) (hv : u < v) (hx : v < x) :
    part x m u + part x m v ≤ (x - u + (x - v)) / (u - m) := by
  rw [add_div]
  exact add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr hx.le) (sub_pos.mpr hu)
    (sub_le_sub_right hv.le m)) _

theorem costs :
    part P.x F.L.m P.u + part P.x F.L.m P.v < 1 / 2 ∧
    part P.x P.r P.u + part P.x P.r P.v < 1 := by
  constructor
  · refine (total F.earlier P.uv P.vx).trans_lt ((div_lt_iff₀ (sub_pos.mpr F.earlier)).mpr ?_)
    have h := F.early
    unfold Data.Δ at h
    linarith only [h]
  · refine (total P.ru P.uv P.vx).trans_lt ((div_lt_one (sub_pos.mpr P.ru)).mpr ?_)
    have h := P.separation
    unfold Data.Δ at h
    linarith only [h,P.ra]

theorem bound {t : ℝ} (hu : P.u ≤ t) (hx : t < P.x) (hm : 0 ≤ F.L.m) :
    F.near t ≤ (2 * part P.x F.L.m t - part P.x P.r t) * gap P.x t := by
  rw [sub_mul,mul_assoc,times hx,times hx,← mul_div_assoc,mul_one]
  exact sub_le_self _ (P.ew.slope_nonneg (P.up.trans_le hu)) |>.trans
    (sub_le_sub (F.L.before hm (F.earlier.trans_le hu)) le_rfl)

theorem negative {t : ℝ} (hu : P.u ≤ t) (hx : t < P.x) (hm : F.L.m < 0) :
    F.near t ≤ part P.x F.L.m t * gap P.x t := by
  rw [times hx]
  have hr := P.ru.trans_le hu
  have ht := P.up.trans_le hu
  have hh := one_div_le_one_div_of_le (sub_pos.mpr hr) (sub_le_self t P.rp.le)
  unfold near
  linarith only [F.L.left hm ht,hh,P.ew.slope_nonneg ht]

end Neighbour

end
end SPR.N8.Twin
