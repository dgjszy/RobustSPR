import SPR.General.RadiusBound.IntegerPolynomials

/-!
# The fixed degree-fifteen rational test from G151

The listed entries are Gaussian integer numerators of the coefficients
of the single polynomial `P`, with a shared positive denominator.
The four inputs to the Bernstein calculation are expressed using the
same data and exact polynomial operations.
-/
namespace SPR.General.RadiusBound.RationalTest

open IntPoly

/-- Common denominator of the real and imaginary coefficients of `P`. -/
def denominator : ℤ := 3051757812500000

private def realNumerators : List ℤ :=
  -(61 * (denominator / 3125)) ::
    [139345, 60507, 27558, 16047, 13546, 10327, 7505, 6112,
      5948, 5448, 4541, 3597, 2807, 1739, 575].map (· * (denominator / 100000))

private def imagNumerators : List ℤ :=
  0 :: (174102456019871 * (denominator / 610351562500000)) ::
    [67035, 46403, 32169, 22678, 18871, 13864, 9823, 6588,
      5012, 3277, 1819, 403, -233, -376].map (· * (denominator / 100000))

/-- Ascending numerator pair at index `j`, extended by zero. -/
def numerator (j : ℕ) : ℤ × ℤ :=
  (coeff realNumerators j, coeff imagNumerators j)

/-- The fixed complex polynomial divided by its common positive denominator. -/
noncomputable def test (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 16, ((numerator j).1 + Complex.I * (numerator j).2) * z ^ j) /
    (denominator : ℂ)

/-- Möbius argument of the test on the whole real line. -/
noncomputable def cayley (v : ℝ) : ℂ :=
  ((v : ℂ) + 1 - Complex.I) / ((v : ℂ) + 1 + Complex.I)

/-- The primitive of the bounded rational test. -/
noncomputable def primitive (v : ℝ) : ℂ :=
  -(v : ℂ) + test (cayley v)

/-- The rational derivative on the real line in its cleared form. -/
noncomputable def slope (v : ℝ) : ℂ :=
  -1 + (2 * Complex.I) *
    (∑ j ∈ Finset.range 16,
      (j : ℂ) * ((numerator j).1 + Complex.I * (numerator j).2) * cayley v ^ j) /
      ((denominator : ℂ) * (((v : ℂ) + 1) ^ 2 + 1))

private abbrev Pair := IntPoly × IntPoly

private def times (p q : Pair) : Pair :=
  (add (mul p.1 q.1) (scale (-1) (mul p.2 q.2)),
    add (mul p.1 q.2) (mul p.2 q.1))

private def raise (p : Pair) : ℕ → Pair
  | 0 => ([1], [])
  | n + 1 => times p (raise p n)

private def modulus (a d : IntPoly) : IntPoly :=
  add (pow a 2) (pow d 2)

private def square (a d : IntPoly) : Pair :=
  (add (pow a 2) (scale (-1) (pow d 2)), scale (-2) (mul a d))

private def clearedTerm (a d : IntPoly) (j : ℕ) : Pair :=
  let z := raise (square a d) j
  let p := times ([(numerator j).1], [(numerator j).2]) z
  let q := pow (modulus a d) (15 - j)
  (mul p.1 q, mul p.2 q)

private def cleared (a d : IntPoly) (weighted : Bool) : Pair :=
  let terms := (List.range 16).map fun j : ℕ ↦
    let s := if weighted then (j : ℤ) else 1
    let p := clearedTerm a d j
    (scale s p.1, scale s p.2)
  (sum (terms.map Prod.fst), sum (terms.map Prod.snd))

/-- The polynomial (Q(v)=(v+1)^2+1). -/
def q : IntPoly := [2, 2, 1]

private def q16 : IntPoly := scale denominator (pow q 16)

private def realSlopeNumerator : IntPoly :=
  add (scale (-1) q16) (scale (-2) (cleared [1, 1] [1] true).2)

private def imagSlopeNumerator : IntPoly :=
  scale 2 (cleared [1, 1] [1] true).1

/-- G151's first polynomial after multiplication by `1000 * denominator`. -/
def formula0 : IntPoly :=
  add (scale 1000 imagSlopeNumerator) (scale 1847 q16)

/-- G151's left sloping side, scaled by `4000 * denominator`. -/
def formula1 : IntPoly :=
  add (add (scale 10480 q16) (scale (-4000) realSlopeNumerator)) (scale (-5) formula0)

/-- G151's right sloping side, scaled by `5000 * denominator`. -/
def formula2 : IntPoly :=
  add (add (scale 13100 q16) (scale 5000 realSlopeNumerator)) (scale (-4) formula0)

/-- G151's fourth numerator before division by (1-t^2), scaled by the common denominator. -/
def formula3Numerator : IntPoly :=
  add (cleared [1, 1] [0, 1] false).1
    (scale (-denominator) (shift (pow (modulus [1, 1] [0, 1]) 15)))


private noncomputable def valuePair (x : ℝ) (p : Pair) : ℂ :=
  ((eval x p.1 : ℝ) : ℂ) + Complex.I * ((eval x p.2 : ℝ) : ℂ)

private theorem value_times (x : ℝ) (p q : Pair) :
    valuePair x (times p q) = valuePair x p * valuePair x q := by
  apply Complex.ext
  · simp [valuePair, times, Complex.mul_re, Complex.mul_im]
    ring
  · simp [valuePair, times, Complex.mul_re, Complex.mul_im]

private theorem value_raise (x : ℝ) (p : Pair) (n : ℕ) :
    valuePair x (raise p n) = valuePair x p ^ n := by
  induction n with
  | zero => simp [valuePair, raise]
  | succ n ih => rw [raise, value_times, ih, pow_succ']

private theorem value_square (x : ℝ) (a d : IntPoly) :
    valuePair x (square a d) = (((eval x a : ℝ) : ℂ) - Complex.I * ((eval x d : ℝ) : ℂ)) ^ 2 := by
  apply Complex.ext
  · simp [valuePair, square, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  · simp [valuePair, square, pow_two, Complex.mul_re, Complex.mul_im]
    ring

private theorem value_term (x : ℝ) (a d : IntPoly) (j : ℕ) :
    valuePair x (clearedTerm a d j) =
      ((numerator j).1 + Complex.I * (numerator j).2) *
        (((eval x a : ℝ) : ℂ) - Complex.I * ((eval x d : ℝ) : ℂ)) ^ (2*j) *
          ((eval x (modulus a d) : ℝ) : ℂ) ^ (15-j) := by
  have he (p : Pair) (q : IntPoly) :
      valuePair x (mul p.1 q, mul p.2 q) = valuePair x p * ((eval x q : ℝ) : ℂ) := by
    simp only [valuePair, eval_mul, Complex.ofReal_mul]
    ring
  unfold clearedTerm
  rw [he, value_times, value_raise, value_square, eval_pow, Complex.ofReal_pow, ← pow_mul]
  simp [valuePair]

private theorem value_sum_pairs (x : ℝ) (l : List Pair) :
    valuePair x (sum (l.map Prod.fst), sum (l.map Prod.snd)) =
      (l.map (valuePair x)).sum := by
  induction l with
  | nil => simp [valuePair, sum]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp [valuePair, sum, Complex.ofReal_add]
    ring

private theorem value_scale_pair (x : ℝ) (k : ℤ) (p : Pair) :
    valuePair x (scale k p.1, scale k p.2) = (k : ℂ) * valuePair x p := by
  simp [valuePair, Complex.ofReal_mul]
  ring

/-- The general Cayley argument used for both polynomial charts. -/
noncomputable def chart (a d : ℝ) : ℂ :=
  ((a : ℂ) - Complex.I * (d : ℂ))^2 / ((a^2+d^2 : ℝ) : ℂ)

private theorem value_cleared (x : ℝ) (a d : IntPoly) (weight : Bool)
    (hq : eval x a ^ 2 + eval x d ^ 2 ≠ 0) :
    valuePair x (cleared a d weight) =
      ((eval x a ^ 2 + eval x d ^ 2 : ℝ) : ℂ)^15 *
        ∑ j ∈ Finset.range 16, (if weight then (j : ℂ) else 1) *
          ((numerator j).1 + Complex.I * (numerator j).2) *
          chart (eval x a) (eval x d)^j := by
  unfold cleared
  rw [value_sum_pairs, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
  simp only [List.toFinset_range, Function.comp_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 15 := by have := Finset.mem_range.mp hj; omega
  let Q : ℂ := ((eval x a ^ 2 + eval x d ^ 2 : ℝ) : ℂ)
  let N : ℂ := (((eval x a : ℝ) : ℂ) - Complex.I * ((eval x d : ℝ) : ℂ))^2
  have hQ : Q ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [value_scale_pair, value_term, show eval x (modulus a d) = eval x a^2+eval x d^2 by
    simp [modulus]]
  rw [show ((if weight then (j : ℤ) else 1 : ℤ) : ℂ) =
      if weight then (j : ℂ) else 1 by cases weight <;> simp]
  change _ * (_ * _ ^ (2*j) * Q^(15-j)) = Q^15 * (_ * _ * (N/Q)^j)
  have hh : Q^15 = Q^(15-j)*Q^j := by rw [← pow_add, show 15-j+j=15 by omega]
  rw [pow_mul, div_pow, hh]
  field_simp [hQ]
  ring

/-- The square on the rationalized chart equals the original Möbius value. -/
theorem cayley_eq_chart (v : ℝ) : cayley v = chart (v+1) 1 := by
  unfold cayley chart
  have h₁ : ((v : ℂ) + 1 + Complex.I) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  have h₂ : ((v : ℂ) + 1 - Complex.I) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  push_cast
  rw [mul_one, one_pow]
  have he : ((v : ℂ)+1)^2 + 1 = ((v : ℂ)+1-Complex.I)*((v : ℂ)+1+Complex.I) := by
    linear_combination Complex.I_sq
  rw [he]
  field_simp [h₁, h₂]
  <;> ring

private theorem q_eval (x : ℝ) : eval x q = (x+1)^2+1 := by
  simp [q]
  ring

private theorem denominator_pos : (0 : ℝ) < denominator := by norm_num [denominator]

private theorem cleared_slope (v : ℝ) :
    ((eval v realSlopeNumerator : ℝ) : ℂ) + Complex.I * ((eval v imagSlopeNumerator : ℝ) : ℂ) =
      ((eval v q16 : ℝ) : ℂ) * slope v := by
  have hq : (v+1)^2 + (1 : ℝ)^2 ≠ 0 := by positivity
  have he := value_cleared v [1, 1] [1] true (by simpa [add_comm (1 : ℝ)] using hq)
  simp only [eval_cons, Int.cast_one, eval_nil, mul_zero, add_zero, mul_one,
    if_true, add_comm (1 : ℝ) v] at he
  rw [← cayley_eq_chart] at he
  have hD : (denominator : ℂ) ≠ 0 := by norm_num [denominator]
  have hQ : ((v : ℂ)+1)^2+1 ≠ 0 := by
    exact_mod_cast (show (v+1)^2+1 ≠ 0 by positivity)
  have hsum : ((eval v q16 : ℝ) : ℂ) =
      (denominator : ℂ)*(((v : ℂ)+1)^2+1)^16 := by
    simp only [q16, eval_scale, eval_pow, q_eval, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_add, Complex.ofReal_one]
  have hum : valuePair v (cleared [1,1] [1] true) =
      (((v : ℂ)+1)^2+1)^15 * ∑ j ∈ Finset.range 16,
        (j : ℂ)*((numerator j).1+Complex.I*(numerator j).2)*cayley v^j := by
    simpa [add_comm (1 : ℝ), Complex.ofReal_add, Complex.ofReal_pow] using he
  calc
    _ = -((eval v q16 : ℝ) : ℂ) + 2*Complex.I*valuePair v (cleared [1,1] [1] true) := by
      simp only [realSlopeNumerator, imagSlopeNumerator, eval_add, eval_scale,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast, valuePair]
      norm_num
      ring_nf
      rw [Complex.I_sq]
      ring
    _ = _ := by
      rw [hsum, hum, slope]
      field_simp [hD, hQ]

/-- The two cleared slope components share a strictly positive scale. -/
theorem slope_numerators (v : ℝ) :
    eval v realSlopeNumerator = eval v q16 * (slope v).re ∧
    eval v imagSlopeNumerator = eval v q16 * (slope v).im := by
  have h := cleared_slope v
  constructor
  · simpa [Complex.mul_re] using congrArg Complex.re h
  · simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im h

/-- The common magnitude used to clear the slope. -/
theorem q16_eval (v : ℝ) :
    eval v q16 = (denominator : ℝ)*((v+1)^2+1)^16 := by
  rw [q16, eval_scale, eval_pow, q_eval]

theorem q16_pos (v : ℝ) : 0 < eval v q16 := by
  rw [q16, eval_scale, eval_pow, q_eval]
  exact mul_pos denominator_pos (pow_pos (by positivity) _)

/-- Exact first triangle test after clearing its positive denominator. -/
theorem eval_formula0 (v : ℝ) :
    eval v formula0 = 1000 * eval v q16 * ((slope v).im + 1847/1000) := by
  simp only [formula0, eval_add, eval_scale, (slope_numerators v).2]
  push_cast
  ring

/-- Exact left sloping side after clearing its positive denominator. -/
theorem eval_formula1 (v : ℝ) :
    eval v formula1 = 4000 * eval v q16 *
      (131/50 - (slope v).re - (5/4)*((slope v).im + 1847/1000)) := by
  simp only [formula1, eval_add, eval_scale, (slope_numerators v).1, eval_formula0]
  push_cast
  ring

/-- Exact right sloping side after clearing its positive denominator. -/
theorem eval_formula2 (v : ℝ) :
    eval v formula2 = 5000 * eval v q16 *
      (131/50 + (slope v).re - (4/5)*((slope v).im + 1847/1000)) := by
  simp only [formula2, eval_add, eval_scale, (slope_numerators v).1, eval_formula0]
  push_cast
  ring

/-- Exact numerator in the reciprocal chart used on the exterior real rays. -/
theorem eval_formula3Numerator (t : ℝ) :
    eval t formula3Numerator =
      (denominator : ℝ)*((1+t)^2+t^2)^15 * ((test (chart (1+t) t)).re-t) := by
  have hp : 0 < (1+t)^2+t^2 := by nlinarith [sq_nonneg (2*t+1)]
  have he := value_cleared t [1, 1] [0, 1] false (by simpa using hp.ne')
  simp only [eval_cons, Int.cast_one, Int.cast_zero, eval_nil, mul_zero,
    add_zero, mul_one, zero_add, Bool.false_eq, if_false, one_mul] at he
  have hD : (denominator : ℂ) ≠ 0 := by norm_num [denominator]
  have he' : valuePair t (cleared [1, 1] [0, 1] false) =
       ((denominator : ℝ)*((1+t)^2+t^2)^15 : ℝ) * test (chart (1+t) t) := by
    rw [he, test]
    push_cast
    field_simp [hD]
  have hRe := congrArg Complex.re he'
  simp only [valuePair, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, sub_self] at hRe
  have hq' : eval t (modulus [1, 1] [0, 1]) = (1+t)^2+t^2 := by simp [modulus]
  rw [formula3Numerator, eval_add, eval_scale, eval_shift, eval_pow, hq', hRe]
  push_cast
  ring

end SPR.General.RadiusBound.RationalTest
