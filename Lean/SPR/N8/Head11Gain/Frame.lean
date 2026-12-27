import SPR.N8.BandTables12.Closed

/-!
# Physical head of 011 in units of the second weak even root
-/

namespace SPR.N8.Head11Gain

noncomputable section

/-- z is the ratio r/a. β is G/W(ξ), unchanged by the normalization. -/
structure Frame where
  a : ℝ
  b : ℝ
  c : ℝ
  z : ℝ
  η : ℝ
  ξ : ℝ
  π : ℝ
  i : ℝ
  n : ℝ
  β : ℝ

namespace Frame

variable (R : Frame)
def r := R.a * R.z
def rate := R.z / R.c
def I := R.i - R.π - R.a
def J (t : ℝ) := (t - R.r) * (1 - t) * (R.π - t) / (t * (R.c - t))

end Frame

/-- The two early upper-even contacts, the initial gain cost and the
distance left by the two widths. -/
structure Valid (R : Frame) : Prop where
  ap : 0 < R.a
  aη : R.a < R.η
  ηb : R.η < R.b
  bc : R.b < R.c
  c1 : R.c < 1
  cπ : R.c < R.π
  ηξ : R.η < R.ξ
  ξπ : R.ξ < R.π
  sum : R.a + R.π < R.i
  i1 : 1 < R.i
  inp : R.i < R.n
  zp : 0 < R.z
  z2 : 2 * R.z < 1
  bp : 0 < R.β
  half : R.a * R.b < 2 * ((R.a - R.r) * (R.b - R.r))
  angle : R.J R.b < R.J R.a
  unit : (1 - R.ξ) * (R.i - R.r) < (R.i - R.ξ) * (R.c - R.r)
  price : R.β * R.c * (R.i - R.a) < R.z * R.i
  gain : R.η * (R.i - R.π + (R.ξ - R.η)) < R.rate * R.a * R.i
  distance : R.a * R.π < R.I * (R.n - R.i)

end
end SPR.N8.Head11Gain
