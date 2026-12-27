import SPR.N9.LowJet.Rows

/-!
# Recover unscaled points and nonnegative weights
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


theorem mix_nonneg {x a b : ℝ} (hx : Unit x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix x a b := by
  simp only [mix,N,Nat.cast_one]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha) (mul_nonneg hx.1 hb)

theorem Weights.nonneg (s : Weights) {y w r : ℝ} (hy : Unit y) (hw : Unit w) (hr : Unit r) :
    0 ≤ s.read y w r := by
  unfold read
  apply mix_nonneg hy <;> apply mix_nonneg hw <;> apply mix_nonneg hr <;> exact Nat.cast_nonneg _

namespace Row
variable {s : Row} {h l w a y r : ℝ}

/-- A point expressed in local coordinates, including a face shared with another row. -/
structure Fits (s : Row) (l a y r : ℝ) : Prop where
  yp : 0 < s.ys
  rp : 0 < s.rs
  yval : s.yl + s.yd * y = l * s.ys
  rval : s.rl + s.rd * r = a * s.rs
  yu : Unit y
  ru : Unit r

theorem insert (hs : s.test = true) (hy : Unit y) (hr : Unit r)
    (hh : Unit (2 * h)) (hw : Unit w) :
    0 ≤ value (pt (2 * h) y w r (s.e.read y w r) (s.d.read y w r)) s.root := by
  have he := closed4 hs hh hy hw hr
  unfold second at he
  have hd : 0 ≤ value (pt (2 * h) y w r 0 (s.d.read y w r)) s.first := by
    refine pull he ?_ ?_ ?_
    · norm_num [N,value]
    · simp only [N,value,Nat.cast_one,mul_one]
      rfl
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  unfold first at hd
  refine pull hd ?_ ?_ ?_
  · norm_num [N,value]
  · simp only [N,value,Nat.cast_one,mul_one]
    rfl
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)

theorem evaluate (hs : s.test = true) (hf : s.Fits l a y r)
    (hh : Unit (2 * h)) (hw : Unit w) :
    0 ≤ form s.n h l w a (s.e.read y w r) (s.d.read y w r) := by
  let e := s.e.read y w r
  let d := s.d.read y w r
  have he := insert hs hf.yu hf.ru hh hw
  unfold root at he
  have ha : 0 ≤ value (pt (2 * h) y w a e d) s.ratio := by
    refine pull he (Nat.cast_pos.mpr hf.rp) hf.rval ?_
    intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  unfold ratio at ha
  have hl : 0 ≤ value (pt (2 * h) l w a e d) s.axis := by
    refine pull ha (Nat.cast_pos.mpr hf.yp) hf.yval ?_
    intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  unfold axis at hl
  refine pull (x := pt h l w a e d) hl ?_ ?_ ?_
  · norm_num [N,value]
  · change 2 * h = h * (2:ℕ)
    push_cast
    ring
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
end Row
end
end SPR.N9.LowJet
