import SPR.N9.WindowProof.Discount

/-!
# Fourth reading with two caps

Multiplication by θ preserves the minimum, so both the bare price
and the adjusted one must be retained before applying the unit cap.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem fourth_delta (f : Ready c v) {b : ℕ} (hb : val b ≤ v.b) :
    val (divD (mulD (mulD c.gap c.x) b) (scale - mulD c.x b)) ≤ v.δ / (v.K - 1) := by
  have he := prod_lower (prod_lower f.gap f.x.le) hb
  have hd := diff_upper unit.ge (prod_lower f.x.le hb)
  apply (ratio_lower he hd (sub_pos.mpr v.xbu)).trans_eq
  rw [mul_assoc,v.xb,mul_one_div,one_sub_div v.Kp.ne',
    div_div_div_cancel_right₀ v.Kp.ne']

theorem fourth_ratio (f : Ready c v) :
    val (share (scale - c.X) c.Y) ≤ (v.L - 1) / (v.h - 1) := by
  apply (lower_of_pair (diff_lower unit.le f.X v.xu.le) f.Y v.yp.le).trans_eq
  have he : 1 - v.x = (v.L - 1) * v.x := by rw [sub_mul,v.Lx,one_mul]
  have ht : 1 - v.x + v.y = (v.h - 1) * v.x := by rw [sub_mul,v.hx]; ring
  rw [ht,he,mul_div_mul_right _ _ v.xp.ne']

theorem fourth_G (f : Ready c v) (h : Laws v) (hu : Higher u v)
    {b : ℕ} (hb : val b ≤ v.b) :
    val (fourth c u b) ≤ min 1 v.G := by
  have he := prod_lower (prod_lower hu.price (fourth_ratio f))
    (addL unit.le (fourth_delta f hb))
  dsimp only [fourth]
  rw [small,small,unit]
  apply le_min (min_le_left _ _)
  apply le_trans _ h.free.fourth.le
  rw [mul_min_of_nonneg _ _ v.θp.le,mul_one]
  apply min_le_min le_rfl (min_le_min hu.price ?_)
  apply he.trans_eq
  rw [LowWindow.Chart.fourth]
  ring

theorem nextG_le (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) (hl : Lower l v) {b : ℕ} (hb : val b ≤ v.b) :
    val (nextG c s u l b) ≤ min 1 v.G :=
  lower_hi w.g (lower_hi (price_terms f w h hu hl)
    (lower_hi (discount_G f h hu hl) (fourth_G f h hu hb)))

theorem s_top (f : Ready c v) (w : Valid s v) {a : ℕ} (ht : v.t ≤ val a) :
    v.s ≤ val (lo s.s (c.E + mulU (scale - c.E) a)) := by
  apply upper_lo w.sMax
  rw [sum]
  have hv := prod_upper (diff_upper unit.ge (le_refl (val c.E))) ht v.tp.le
  linarith only [hv,v.low,mul_le_mul_of_nonneg_right f.E (sub_pos.mpr v.tu).le]

theorem t_unit (c : Tile) (w : Valid s v) (u : WindowCalc.High)
    (l : WindowCalc.Low) (g : ℕ) : val (nextT c s u l g) ≤ 1 := by
  rw [nextT,small]
  exact (min_le_left _ _).trans w.Tu

end SPR.N9.WindowProof
end
