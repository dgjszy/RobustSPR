import SPR.N9.Secant.Pair

/-!
# Comparing a product of two chords with a single chord

The coefficients are normalized at zero. All comparisons are made at
the same two locations. A positive intercept is essential when normalizing.
-/

noncomputable section

namespace SPR.N9.Chord9
open Secant

variable {x y a b k : ℝ}

/-- Reading of the line through (0,1) and (y,Y), in slope units. -/
def rate (y Y : ℝ) : ℝ := (1 - Y) / y

/-- Conditions on the two low slopes at the right endpoint. -/
structure Good (y a : ℝ) : Prop where
  pos : 0 < a
  end_lt : a * y < 1

theorem Good.before (ha : Good y a) (h : x < y) : 0 < 1 - a * x :=
  sub_pos.mpr ((mul_lt_mul_of_pos_left h ha.pos).trans ha.end_lt)

theorem Good.right (ha : Good y a) : 0 < 1 - a * y := sub_pos.mpr ha.end_lt

/-- The product is proportional at both nodes to a single affine factor. -/
def mix (x y a b : ℝ) := (a + b - a * b * (x + y)) / (1 - a * b * x * y)

theorem normal (hx : 0 < x) (h : x < y) (ha : Good y a) (hb : Good y b) :
    0 < 1 - a * b * x * y := by
  rw [show a * b * x * y = (a * x) * (b * y) by ring]
  exact sub_pos.mpr ((mul_lt_of_lt_one_right (mul_pos ha.pos hx) hb.end_lt).trans
    (sub_pos.mp (ha.before h)))

theorem mix_left (hx : 0 < x) (h : x < y) (ha : Good y a) (hb : Good y b) :
    a < mix x y a b := by
  rw [mix,lt_div_iff₀ (normal hx h ha hb)]
  linarith only [mul_pos hb.pos (mul_pos (ha.before h) ha.right)]

theorem mix_right (hx : 0 < x) (h : x < y) (ha : Good y a) (hb : Good y b) :
    b < mix x y a b := by
  rw [show mix x y a b = mix x y b a by unfold mix; rw [mul_comm a b,add_comm]]
  exact mix_left hx h hb ha

/-- Comparison without division by the high pair's intercept. -/
theorem mix_lt (hx : 0 < x) (h : x < y) (ha : Good y a) (hb : Good y b)
    (ht : (1 - k * y) * ((1 - a * x) * (1 - b * x)) < (1 - k * x) * ((1 - a * y) * (1 - b * y))) :
    mix x y a b < k := by
  rw [mix,div_lt_iff₀ (normal hx h ha hb)]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr h).le
  linarith only [ht]

theorem rate_eq (hy : 0 < y) (Y : ℝ) : 1 - rate y Y * y = Y := by
  rw [rate,div_mul_cancel₀ _ hy.ne',sub_sub_cancel]

theorem rate_good (hy : 0 < y) {Y : ℝ} (hp : 0 < Y) (hu : Y < 1) :
    Good y (rate y Y) :=
  ⟨div_pos (sub_pos.mpr hu) hy,sub_pos.mp (by rw [rate_eq hy]; exact hp)⟩

theorem low_interior (hx : 0 < x) (h : x < y) {X Y : ℝ}
    (hc : 1 < cut x y X Y) : 1 - rate y Y * x < X := by
  have hy := hx.trans h
  rw [cut,lt_div_iff₀ (sub_pos.mpr h)] at hc
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [hc,congrArg (fun z : ℝ => z * x) (rate_eq hy Y)]

theorem high_interior (hx : 0 < x) (h : x < y) {X Y : ℝ}
    (hc : cut x y X Y < 1) : X < 1 - rate y Y * x := by
  have hy := hx.trans h
  rw [cut,div_lt_iff₀ (sub_pos.mpr h)] at hc
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [hc,congrArg (fun z : ℝ => z * x) (rate_eq hy Y)]

end SPR.N9.Chord9
end
