import SPR.N9.WindowProof.Weak

/-!
# Third contact over the entire upper - share interval

After clearing a positive denominator the test is affine in the
share. Its two endpoints are the actual reading and one.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}

def slope (v : Data9) (w : ℝ) := v.m * v.R * (v.R + (v.P - v.R) * w)

def paid (v : Data9) := (v.s - v.P) / (1 - v.e)

theorem paid_pos (v : Data9) : 0 < paid v := div_pos (sub_pos.mpr v.Ps) (sub_pos.mpr v.eu)

theorem base_third (h : Laws v) :
    v.θ * v.s * v.d * (1 - v.U) < (v.s - v.r) * (v.d + v.y) * paid v := by
  rw [paid,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr v.eu)]
  have hd : v.d = (v.L - v.e) * v.x := by
    rw [sub_mul,v.Lx]; rfl
  have he : v.d + v.y = (v.h - v.e) * v.x := by
    rw [sub_mul,v.hx,LowWindow.Chart.d]
    ring
  rw [he,hd]
  linarith only [mul_lt_mul_of_pos_right h.early.third v.xp]

theorem slope_lt {w : ℝ} (hw : w ≤ 1) : slope v w < v.s^2 := by
  have hm : v.m * v.R < v.s := (mul_le_of_le_one_left v.Rp.le (min_le_left _ _)).trans_lt
    (v.RP.trans v.Ps)
  have hc : v.R + (v.P - v.R) * w ≤ v.P := by
    linarith only [mul_le_of_le_one_right (sub_pos.mpr v.RP).le hw]
  rw [slope,sq]
  exact (mul_le_mul_of_nonneg_left hc (mul_pos v.mp v.Rp).le).trans_lt
    (mul_lt_mul hm v.Ps.le v.Pp v.sp.le)

theorem third_at (h : Laws v) :
    v.θ * (1 - v.U) * v.d * v.s^2 < (v.s^2 - slope v v.U) * (v.d + v.y) * paid v := by
  have hh := mul_lt_mul_of_pos_right (base_third h) v.sp
  have hd : slope v v.U < v.r * v.s := by
    rw [slope,← v.ident]
    linarith only [h.early.first]
  linarith only [hh,mul_lt_mul_of_pos_right hd (mul_pos (add_pos v.dp v.yp) (paid_pos v))]

theorem third_at_upper (h : Laws v) {w : ℝ} (hl : v.U ≤ w) (hu : w ≤ 1) :
    v.θ * (1 - w) * v.d * v.s^2 ≤ (v.s^2 - slope v w) * (v.d + v.y) * paid v := by
  have he := mul_le_mul_of_nonneg_left (third_at h).le (sub_nonneg.mpr hu)
  have hp := mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg
    (sub_pos.mpr (slope_lt (v:=v) (le_refl (1 : ℝ)))).le
    (mul_pos (add_pos v.dp v.yp) (paid_pos v)).le)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr v.Uu)
  unfold slope at *
  linarith only [he,hp]

theorem charge_third (h : Laws v) {w : ℝ} (hl : v.U ≤ w) (hu : w ≤ 1) :
    v.θ * (1 - w) / (1 - slope v w / v.s^2) * v.d / (v.d + v.y) ≤ paid v := by
  have hs := sq_pos_of_pos v.sp
  have he := sub_pos.mpr (slope_lt (v:=v) hu)
  have hd := add_pos v.dp v.yp
  rw [one_sub_div hs.ne',div_div_eq_mul_div,div_mul_eq_mul_div,div_div,
    div_le_iff₀ (mul_pos he hd)]
  linarith only [third_at_upper h hl hu]

theorem projected (f : Ready c v) (hu : Higher u v) {a : ℕ}
    (ha : val a ≤ 1) :
    val (mulD (mulD (lo scale u.B) c.r) (c.r + mulD a (c.p - c.r))) ≤ slope v (val a) := by
  apply prod_lower (prod_lower (clamp hu.B) f.r.le)
  rw [sum]
  have hm := mul_lower a (c.p - c.r)
  rw [sub,max_eq_right (sub_nonneg.mpr f.rp)] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left f.r.le (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left f.p.le (nn a)]

theorem lowerThird_le (f : Ready c v) (w : Valid s v) (hu : Higher u v)
    (h : Laws v) {a : ℕ} (hl : v.U ≤ val a) (ha : val a ≤ 1) :
    val (lowerThird c s u a) ≤ paid v := by
  have hs := prod_upper w.sMax w.sMax v.sp.le
  rw [← sq] at hs
  have hy := sq_pos_of_pos v.sp
  have hx := (div_lt_one hy).mpr (slope_lt (v:=v) ha)
  have hd := diff_upper unit.ge (ratio_lower (projected f hu ha) hs hy)
  have hm := ratio_lower (prod_lower hu.price (diff_lower unit.le le_rfl ha))
    hd (sub_pos.mpr hx)
  let q := v.θ * (1 - val a) / (1 - slope v (val a) / v.s^2)
  have ht : 0 < val c.d + val c.Y := add_pos_of_nonneg_of_pos (nn _) (v.yp.trans_le f.Y)
  refine le_trans ?_ (charge_third h hl ha)
  apply (ratio_lower (prod_lower hm (le_refl (val c.d))) (sum _ _).ge ht).trans
  change q * val c.d / (val c.d + val c.Y) ≤ q * v.d / (v.d + v.y)
  rw [div_le_div_iff₀ ht (add_pos v.dp v.yp)]
  have hq : 0 ≤ q := (nn _).trans hm
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul f.d f.Y v.yp.le v.dp.le) hq]

end SPR.N9.WindowProof
end
