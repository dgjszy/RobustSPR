import SPR.N9.SixValues.Algebra

/-!
# Strict minor directions and the six-point identity

A left-to-right orientation only compares a row with a column.
No assertion is needed about the order of points within either triple
until the strict signs are taken.
-/
namespace SPR.N9.SixValues.Core
noncomputable section

variable {C : Core} {g : ℝ} {i j k u v w : Point}

/-- A divided-difference minor has no hidden scale choice between its columns. -/
theorem Reads.area (hi : C.Reads g i) (hj : C.Reads g j)
    (hu : C.Reads g u) (hv : C.Reads g v)
    (iu : i.t < u.t) (iv : i.t < v.t) (ju : j.t < u.t) (jv : j.t < v.t) :
    (C.Q i.t*C.Q j.t)*(C.Q u.t*C.Q v.t)*i.minor j u v =
    g^2*((j.t-i.t)*(v.t-u.t)*C.mass) := by
  rw [← C.minor]
  unfold Point.minor
  calc
    _ = (C.Q i.t*C.Q u.t*i.slope u)*(C.Q j.t*C.Q v.t*j.slope v)
       -(C.Q i.t*C.Q v.t*i.slope v)*(C.Q j.t*C.Q u.t*j.slope u) := by ring
    _ = _ := by
      rw [hi.secant hu iu,hj.secant hv jv,hi.secant hv iv,hj.secant hu ju]
      ring

/-- A sign test on the readings alone, once the four pole sides are known. -/
theorem Reads.strict (hi : C.Reads g i) (hj : C.Reads g j)
    (hu : C.Reads g u) (hv : C.Reads g v) (hg : 0 < g)
    (ij : i.t < j.t) (ju : j.t < u.t) (uv : u.t < v.t) :
    0 < (C.Q i.t*C.Q j.t)*(C.Q u.t*C.Q v.t)*i.minor j u v := by
  rw [hi.area hj hu hv (ij.trans ju) (ij.trans (ju.trans uv)) ju (ju.trans uv)]
  exact mul_pos (pow_pos hg _) (mul_pos
    (mul_pos (sub_pos.mpr ij) (sub_pos.mpr uv)) C.positive)

/-- The six-value determinant by expansion in one row. -/
theorem Reads.six (hi : C.Reads g i) (hj : C.Reads g j) (hk : C.Reads g k)
    (hu : C.Reads g u) (hv : C.Reads g v) (hw : C.Reads g w)
    (ij : i.t < j.t) (jk : j.t < k.t) (ku : k.t < u.t)
    (uv : u.t < v.t) (vw : v.t < w.t) : i.volume j k u v w = 0 := by
  have ju := jk.trans ku
  have jv := ju.trans uv
  have jw := jv.trans vw
  have kv := ku.trans uv
  have kw := kv.trans vw
  have e : (w.t-v.t)*C.L i.t u.t - (w.t-u.t)*C.L i.t v.t + (v.t-u.t)*C.L i.t w.t = 0 := by
    unfold L
    ring
  have hn := mul_ne_zero (mul_ne_zero hi.regular (mul_ne_zero hj.regular hk.regular))
    (mul_ne_zero hu.regular (mul_ne_zero hv.regular hw.regular))
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  let q := C.Q
  let p := q j.t*q k.t
  calc
    _ = (q i.t*q u.t*i.slope u)*(p*(q v.t*q w.t)*j.minor k v w)
       -(q i.t*q v.t*i.slope v)*(p*(q u.t*q w.t)*j.minor k u w)
       +(q i.t*q w.t*i.slope w)*(p*(q u.t*q v.t)*j.minor k u v) := by
      unfold p q Point.volume
      ring
    _ = 0 := by
      unfold p q
      rw [hi.secant hu (ij.trans ju),hi.secant hv (ij.trans jv),hi.secant hw (ij.trans jw),
        hj.area hk hv hw jv jw kv kw,hj.area hk hu hw ju jw ku kw,hj.area hk hu hv ju jv ku kv]
      linear_combination g^3*(k.t-j.t)*C.mass*e

end
end SPR.N9.SixValues.Core
