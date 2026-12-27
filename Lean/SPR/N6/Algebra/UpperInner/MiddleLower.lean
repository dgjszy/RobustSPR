import SPR.N6.Algebra.UpperInner.Right

/-!
# Width bounds for the upper inner frequency band

Every identity and every coefficient sign below is checked by the Lean kernel.
The five gaps are strictly positive; the two width slacks may vanish.
-/
namespace SPR.N6.UpperInner
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace MiddleLower

def entry00 (d e f g h : ℝ) : ℝ :=
  (((((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((6) * f + ((16) * g)) * f +
    ((14) * g ^ 2)) * f + ((4) * g ^ 3)) * f ^ 2)) * e + ((((((4) * f + ((12) * g)) * f + ((14)
    * g ^ 2)) * f + ((8) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 2)) * d + (((((((4) * f + ((8) *
    g)) * f + ((4) * g ^ 2)) * f ^ 2) * e + (((((12) * f + ((32) * g)) * f + ((28) * g ^ 2)) * f
    + ((8) * g ^ 3)) * f ^ 2)) * e + ((((((12) * f + ((36) * g + ((-2) * h))) * f + (((40) * g +
    ((-4) * h)) * g)) * f + (((20) * g + ((-2) * h)) * g ^ 2)) * f + ((4) * g ^ 4)) * f ^ 2)) *
    e + ((((((4) * f + ((14) * g)) * f + ((18) * g ^ 2)) * f + ((10) * g ^ 3)) * f + ((2) * g ^
    4)) * f ^ 3))) * d + ((((((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((6)
    * f + ((16) * g)) * f + ((14) * g ^ 2)) * f + ((4) * g ^ 3)) * f ^ 2)) * e + ((((((8) * f +
    ((24) * g + ((-2) * h))) * f + (((26) * g + ((-4) * h)) * g)) * f + (((12) * g + ((-2) * h))
    * g ^ 2)) * f + ((2) * g ^ 4)) * f ^ 2)) * e + ((((((4) * f + ((14) * g)) * f + ((18) * g ^
    2)) * f + ((10) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 3)) * e)

def entry00S (d e f g h : ℝ) : ℝ :=
  ((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * f ^ 3) * e

/-- The second-width term and a strictly positive polynomial remainder suffice. -/
theorem entry00_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) :
    0 < entry00 d e f g h := by
  have hMS : 0 ≤ entry00S d e f g h := by unfold entry00S; positivity
  apply positive_of_slack_remainder (scale := 1) (by norm_num) (mul_nonneg hS hMS)
  unfold entry00 entry00S secondSlack
  ring_nf
  positivity

def entry01 (d e f g h : ℝ) : ℝ :=
  (((((((3) * f + ((6) * g)) * f + ((3) * g ^ 2)) * f ^ 2) * e + (((((7) * f + ((19) * g)) * f +
    ((17) * g ^ 2)) * f + ((5) * g ^ 3)) * f ^ 2)) * e + ((((((4) * f + ((13) * g)) * f + ((16)
    * g ^ 2)) * f + ((9) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 2)) * d + (((((((5) * f + ((10) *
    g)) * f + ((5) * g ^ 2)) * f ^ 2) * e + (((((14) * f + ((37) * g + ((-1) * h))) * f + (((32)
    * g + ((-2) * h)) * g)) * f + (((9) * g + ((-1) * h)) * g ^ 2)) * f ^ 2)) * e + ((((((13) *
    f + ((41) * g + ((-2) * h))) * f + (((47) * g + ((-5) * h)) * g)) * f + (((23) * g + ((-4) *
    h)) * g ^ 2)) * f + (((4) * g + ((-1) * h)) * g ^ 3)) * f ^ 2)) * e + ((((((4) * f + ((15) *
    g)) * f + ((21) * g ^ 2)) * f + ((13) * g ^ 3)) * f + ((3) * g ^ 4)) * f ^ 3))) * d +
    ((((((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((7) * f + ((18) * g +
    ((-1) * h))) * f + (((15) * g + ((-2) * h)) * g)) * f + (((4) * g + ((-1) * h)) * g ^ 2)) *
    f ^ 2)) * e + ((((((9) * f + ((28) * g + ((-2) * h))) * f + (((31) * g + ((-5) * h)) * g)) *
    f + (((14) * g + ((-4) * h)) * g ^ 2)) * f + (((2) * g + ((-1) * h)) * g ^ 3)) * f ^ 2)) * e
    + ((((((4) * f + ((15) * g)) * f + ((21) * g ^ 2)) * f + ((13) * g ^ 3)) * f + ((3) * g ^
    4)) * f ^ 3)) * e)

def entry01S (d e f g h : ℝ) : ℝ :=
  (((((1) * f + ((2) * g)) * f + ((1) * g ^ 2)) * f ^ 2) * e + (((((2) * f + ((5) * g)) * f +
    ((4) * g ^ 2)) * f + ((1) * g ^ 3)) * f ^ 2)) * e

/-- The second-width term and a strictly positive polynomial remainder suffice. -/
theorem entry01_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) :
    0 < entry01 d e f g h := by
  have hMS : 0 ≤ entry01S d e f g h := by unfold entry01S; positivity
  apply positive_of_slack_remainder (scale := 1) (by norm_num) (mul_nonneg hS hMS)
  unfold entry01 entry01S secondSlack
  ring_nf
  positivity

def entry02 (d e f g h : ℝ) : ℝ :=
  (((((((4) * f + ((8) * g)) * f + ((4) * g ^ 2)) * f ^ 2) * e + (((((8) * f + ((22) * g)) * f +
    ((20) * g ^ 2)) * f + ((6) * g ^ 3)) * f ^ 2)) * e + ((((((4) * f + ((14) * g)) * f + ((18)
    * g ^ 2)) * f + ((10) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 2)) * d + (((((((6) * f + ((12) *
    g)) * f + ((6) * g ^ 2)) * f ^ 2) * e + (((((16) * f + ((42) * g + ((-2) * h))) * f + (((36)
    * g + ((-4) * h)) * g)) * f + (((10) * g + ((-2) * h)) * g ^ 2)) * f ^ 2)) * e + ((((((14) *
    f + ((46) * g + ((-2) * h))) * f + (((54) * g + ((-6) * h)) * g)) * f + (((26) * g + ((-6) *
    h)) * g ^ 2)) * f + (((4) * g + ((-2) * h)) * g ^ 3)) * f ^ 2)) * e + ((((((4) * f + ((16) *
    g)) * f + ((24) * g ^ 2)) * f + ((16) * g ^ 3)) * f + ((4) * g ^ 4)) * f ^ 3))) * d +
    ((((((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((8) * f + ((20) * g +
    ((-2) * h))) * f + (((16) * g + ((-4) * h)) * g)) * f + (((4) * g + ((-2) * h)) * g ^ 2)) *
    f ^ 2)) * e + ((((((10) * f + ((32) * g + ((-2) * h))) * f + (((36) * g + ((-6) * h)) * g))
    * f + (((16) * g + ((-6) * h)) * g ^ 2)) * f + (((2) * g + ((-2) * h)) * g ^ 3)) * f ^ 2)) *
    e + ((((((4) * f + ((16) * g)) * f + ((24) * g ^ 2)) * f + ((16) * g ^ 3)) * f + ((4) * g ^
    4)) * f ^ 3)) * e)

def entry02S (d e f g h : ℝ) : ℝ :=
  (((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((2) * f + ((6) * g)) * f +
    ((6) * g ^ 2)) * f + ((2) * g ^ 3)) * f ^ 2)) * e

/-- The second-width term and a strictly positive polynomial remainder suffice. -/
theorem entry02_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) :
    0 < entry02 d e f g h := by
  have hMS : 0 ≤ entry02S d e f g h := by unfold entry02S; positivity
  apply positive_of_slack_remainder (scale := 1) (by norm_num) (mul_nonneg hS hMS)
  unfold entry02 entry02S secondSlack
  ring_nf
  positivity

def entry10 (d e f g h : ℝ) : ℝ :=
  (((((((1) * f + ((3) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((3) * f + ((12) * g)) * f +
    ((13) * g ^ 2)) * f + ((4) * g ^ 3)) * f ^ 2)) * e + ((((((2) * f + ((9) * g)) * f + ((12) *
    g ^ 2)) * f + ((7) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 2)) * d + (((((((2) * f + ((6) * g))
    * f + ((4) * g ^ 2)) * f ^ 2) * e + (((((6) * f + ((24) * g)) * f + ((26) * g ^ 2)) * f +
    ((8) * g ^ 3)) * f ^ 2)) * e + ((((((6) * f + ((26) * g + ((-3) * h))) * f + (((34) * g +
    ((-8) * h)) * g)) * f + (((18) * g + ((-5) * h)) * g ^ 2)) * f + ((4) * g ^ 4)) * f ^ 2)) *
    e + ((((((2) * f + ((9) * g + ((-2) * h))) * f + (((14) * g + ((-5) * h)) * g)) * f + (((9)
    * g + ((-4) * h)) * g ^ 2)) * f + (((2) * g + ((-1) * h)) * g ^ 3)) * f ^ 3))) * d +
    ((((((((1) * f + ((3) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((3) * f + ((12) * g)) *
    f + ((13) * g ^ 2)) * f + ((4) * g ^ 3)) * f ^ 2)) * e + ((((((6) * f + ((23) * g + ((-2) *
    h))) * f + (((28) * g + ((-6) * h)) * g + ((-1) * h ^ 2))) * f + ((((13) * g + ((-4) * h)) *
    g + ((-1) * h ^ 2)) * g)) * f + ((2) * g ^ 4)) * f ^ 2)) * e + ((((((6) * f + ((22) * g +
    ((-1) * h))) * f + (((29) * g + ((-2) * h)) * g)) * f + (((16) * g + ((-1) * h)) * g ^ 2)) *
    f + ((3) * g ^ 4)) * f ^ 3)) * e + ((((((2) * f + ((7) * g)) * f + ((9) * g ^ 2)) * f + ((5)
    * g ^ 3)) * f + ((1) * g ^ 4)) * f ^ 4))

def entry10S (d e f g h : ℝ) : ℝ :=
  ((((6) * f + ((14) * g + ((2) * h))) * f + (((8) * g + ((2) * h)) * g)) * f ^ 3) * e + (((((4)
    * f + ((8) * g)) * f + ((4) * g ^ 2)) * f + ((1) * g ^ 3)) * f ^ 3)

/-- The second-width term and a strictly positive polynomial remainder suffice. -/
theorem entry10_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) :
    0 < entry10 d e f g h := by
  have hMS : 0 ≤ entry10S d e f g h := by unfold entry10S; positivity
  apply positive_of_slack_remainder (scale := 2) (by norm_num) (mul_nonneg hS hMS)
  unfold entry10 entry10S secondSlack
  ring_nf
  positivity

def entry11 (d e f g h : ℝ) : ℝ :=
  ((((((((3 / 2)) * f + ((5) * g)) * f + (((7 / 2)) * g ^ 2)) * f ^ 2) * e + ((((((7 / 2)) * f +
    (((29 / 2)) * g)) * f + (((33 / 2)) * g ^ 2)) * f + (((11 / 2)) * g ^ 3)) * f ^ 2)) * e +
    ((((((2) * f + (((19 / 2)) * g)) * f + ((14) * g ^ 2)) * f + (((17 / 2)) * g ^ 3)) * f +
    ((2) * g ^ 4)) * f ^ 2)) * d + ((((((((5 / 2)) * f + (((17 / 2)) * g + (((1 / 2)) * h))) * f
    + (((6) * g + (((1 / 2)) * h)) * g)) * f ^ 2) * e + (((((7) * f + (((57 / 2)) * g + (((-1 /
    2)) * h))) * f + ((((63 / 2)) * g + (((-3 / 2)) * h)) * g)) * f + (((10) * g + ((-1) * h)) *
    g ^ 2)) * f ^ 2)) * e + (((((((13 / 2)) * f + ((29) * g + (((-7 / 2)) * h))) * f + ((((81 /
    2)) * g + (((-19 / 2)) * h)) * g)) * f + (((22) * g + (((-15 / 2)) * h)) * g ^ 2)) * f +
    (((4) * g + (((-3 / 2)) * h)) * g ^ 3)) * f ^ 2)) * e + ((((((2) * f + (((19 / 2)) * g +
    ((-2) * h))) * f + (((16) * g + (((-11 / 2)) * h)) * g)) * f + ((((23 / 2)) * g + ((-5) *
    h)) * g ^ 2)) * f + (((3) * g + (((-3 / 2)) * h)) * g ^ 3)) * f ^ 3))) * d + (((((((((1 /
    2)) * f + (((5 / 2)) * g)) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((3) * f + (((25 / 2)) * g
    + ((-1) * h))) * f + ((((27 / 2)) * g + ((-3) * h)) * g + (((-1 / 2)) * h ^ 2))) * f +
    ((((4) * g + ((-2) * h)) * g + (((-1 / 2)) * h ^ 2)) * g)) * f ^ 2)) * e + ((((((7) * f +
    (((53 / 2)) * g + (((-5 / 2)) * h))) * f + (((33) * g + ((-8) * h)) * g + ((-1) * h ^ 2))) *
    f + (((((31 / 2)) * g + (((-15 / 2)) * h)) * g + (((-3 / 2)) * h ^ 2)) * g)) * f + ((((2) *
    g + ((-2) * h)) * g + (((-1 / 2)) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e + (((((((13 / 2)) * f +
    (((49 / 2)) * g + ((-1) * h))) * f + (((34) * g + (((-5 / 2)) * h)) * g)) * f + ((((41 / 2))
    * g + ((-2) * h)) * g ^ 2)) * f + ((((9 / 2)) * g + (((-1 / 2)) * h)) * g ^ 3)) * f ^ 3)) *
    e + ((((((2) * f + (((15 / 2)) * g)) * f + (((21 / 2)) * g ^ 2)) * f + (((13 / 2)) * g ^ 3))
    * f + (((3 / 2)) * g ^ 4)) * f ^ 4))

def entry11S (d e f g h : ℝ) : ℝ :=
  (((((3) * f + ((7) * g + ((1) * h))) * f + (((4) * g + ((1) * h)) * g)) * f ^ 2) * e + (((((8)
    * f + ((21) * g + ((2) * h))) * f + (((17) * g + ((3) * h)) * g)) * f + (((4) * g + ((1) *
    h)) * g ^ 2)) * f ^ 2)) * e + (((((4) * f + ((10) * g)) * f + ((8) * g ^ 2)) * f + ((2) * g
    ^ 3)) * f ^ 3)

/-- The second-width term and a strictly positive polynomial remainder suffice. -/
theorem entry11_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) :
    0 < entry11 d e f g h := by
  have hMS : 0 ≤ entry11S d e f g h := by unfold entry11S; positivity
  apply positive_of_slack_remainder (scale := 2) (by norm_num) (mul_nonneg hS hMS)
  unfold entry11 entry11S secondSlack
  ring_nf
  positivity

def entry12 (d e f g h : ℝ) : ℝ :=
  (((((((2) * f + ((7) * g)) * f + ((5) * g ^ 2)) * f ^ 2) * e + (((((4) * f + ((17) * g)) * f +
    ((20) * g ^ 2)) * f + ((7) * g ^ 3)) * f ^ 2)) * e + ((((((2) * f + ((10) * g)) * f + ((16)
    * g ^ 2)) * f + ((10) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 2)) * d + (((((((3) * f + ((11) *
    g + ((1) * h))) * f + (((8) * g + ((1) * h)) * g)) * f ^ 2) * e + (((((8) * f + ((33) * g +
    ((-1) * h))) * f + (((37) * g + ((-3) * h)) * g)) * f + (((12) * g + ((-2) * h)) * g ^ 2)) *
    f ^ 2)) * e + ((((((7) * f + ((32) * g + ((-4) * h))) * f + (((47) * g + ((-11) * h)) * g))
    * f + (((26) * g + ((-10) * h)) * g ^ 2)) * f + (((4) * g + ((-3) * h)) * g ^ 3)) * f ^ 2))
    * e + ((((((2) * f + ((10) * g + ((-2) * h))) * f + (((18) * g + ((-6) * h)) * g)) * f +
    (((14) * g + ((-6) * h)) * g ^ 2)) * f + (((4) * g + ((-2) * h)) * g ^ 3)) * f ^ 3))) * d +
    ((((((((2) * g) * f + ((2) * g ^ 2)) * f ^ 2) * e + (((((3) * f + ((13) * g + ((-2) * h))) *
    f + (((14) * g + ((-6) * h)) * g + ((-1) * h ^ 2))) * f + ((((4) * g + ((-4) * h)) * g +
    ((-1) * h ^ 2)) * g)) * f ^ 2)) * e + ((((((8) * f + ((30) * g + ((-3) * h))) * f + (((38) *
    g + ((-10) * h)) * g + ((-1) * h ^ 2))) * f + ((((18) * g + ((-11) * h)) * g + ((-2) * h ^
    2)) * g)) * f + ((((2) * g + ((-4) * h)) * g + ((-1) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e +
    ((((((7) * f + ((27) * g + ((-1) * h))) * f + (((39) * g + ((-3) * h)) * g)) * f + (((25) *
    g + ((-3) * h)) * g ^ 2)) * f + (((6) * g + ((-1) * h)) * g ^ 3)) * f ^ 3)) * e + ((((((2) *
    f + ((8) * g)) * f + ((12) * g ^ 2)) * f + ((8) * g ^ 3)) * f + ((2) * g ^ 4)) * f ^ 4))

def entry12S (d e f g h : ℝ) : ℝ :=
  (((((3) * f + ((7) * g + ((1) * h))) * f + (((4) * g + ((1) * h)) * g)) * f ^ 2) * e + (((((5)
    * f + ((14) * g + ((1) * h))) * f + (((13) * g + ((2) * h)) * g)) * f + (((4) * g + ((1) *
    h)) * g ^ 2)) * f ^ 2)) * e + (((((2) * f + ((6) * g)) * f + ((6) * g ^ 2)) * f + ((2) * g ^
    3)) * f ^ 3)

/-- The second-width term and a strictly positive polynomial remainder suffice. -/
theorem entry12_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) :
    0 < entry12 d e f g h := by
  have hMS : 0 ≤ entry12S d e f g h := by unfold entry12S; positivity
  apply positive_of_slack_remainder (scale := 1) (by norm_num) (mul_nonneg hS hMS)
  unfold entry12 entry12S secondSlack
  ring_nf
  positivity

def frequency0 (d e f g h m : ℝ) : ℝ :=
  ((((((1) * f + ((2) * g)) * f + ((1) * g ^ 2)) * e + (((((1) * m + (2)) * f + (((2) * m + (6))
    * g)) * f + (((1) * m + (6)) * g ^ 2)) * f + ((2) * g ^ 3))) * e + ((((((1) * m + (1)) * f +
    (((2) * m + (4)) * g)) * f + (((1) * m + (6)) * g ^ 2)) * f + ((4) * g ^ 3)) * f + ((1) * g
    ^ 4))) * d + ((((((2) * f + ((4) * g)) * f + ((2) * g ^ 2)) * e + (((((1) * m + (5)) * f +
    (((2) * m + (14)) * g)) * f + (((1) * m + (13)) * g ^ 2)) * f + ((4) * g ^ 3))) * e +
    ((((((2) * m + (4)) * f + (((4) * m + (14)) * g + (((-1) * m) * h))) * f + ((((2) * m +
    (18)) * g + (((-2) * m) * h)) * g)) * f + (((10) * g + (((-1) * m) * h)) * g ^ 2)) * f +
    ((2) * g ^ 4))) * e + (((((((1) * m + (1)) * f + (((3) * m + (4)) * g)) * f + (((3) * m +
    (6)) * g ^ 2)) * f + (((1) * m + (4)) * g ^ 3)) * f + ((1) * g ^ 4)) * f))) * d + (((((((1)
    * f + ((2) * g)) * f + ((1) * g ^ 2)) * e + ((((3) * f + ((8) * g)) * f + ((7) * g ^ 2)) * f
    + ((2) * g ^ 3))) * e + ((((((1) * m + (3)) * f + (((2) * m + (10)) * g + (((-1) * m) * h)))
    * f + ((((1) * m + (12)) * g + (((-2) * m) * h)) * g)) * f + (((6) * g + (((-1) * m) * h)) *
    g ^ 2)) * f + ((1) * g ^ 4))) * e + (((((((1) * m + (1)) * f + (((3) * m + (4)) * g)) * f +
    (((3) * m + (6)) * g ^ 2)) * f + (((1) * m + (4)) * g ^ 3)) * f + ((1) * g ^ 4)) * f)) * e)

theorem ratio_identity0 (d e f g h v : ℝ) (hf : f ≠ 0) :
    2*f^2*frequency0 d e f g h (1+(e+g)*v/f) =
      entry00 d e f g h*(1-v)^2+
      2*entry01 d e f g h*v*(1-v)+entry02 d e f g h*v^2 := by
  unfold frequency0 entry00 entry01 entry02
  field_simp
  ring

def frequency1 (d e f g h m : ℝ) : ℝ :=
  (((((((1 / 2)) * f + (((3 / 2)) * g)) * f + ((1) * g ^ 2)) * e + ((((((1 / 2)) * m + (1)) * f
    + (((2) * m + (4)) * g)) * f + ((((3 / 2)) * m + (5)) * g ^ 2)) * f + ((2) * g ^ 3))) * e +
    (((((((1 / 2)) * m + ((1 / 2))) * f + (((2) * m + ((5 / 2))) * g)) * f + ((((3 / 2)) * m +
    ((9 / 2))) * g ^ 2)) * f + (((7 / 2)) * g ^ 3)) * f + ((1) * g ^ 4))) * d + ((((((1) * f +
    ((3) * g)) * f + ((2) * g ^ 2)) * e + ((((((1 / 2)) * m + ((5 / 2))) * f + ((((5 / 2)) * m +
    ((19 / 2))) * g + ((((1 / 2)) * m + ((-1 / 2))) * h))) * f + ((((2) * m + (11)) * g + ((((1
    / 2)) * m + ((-1 / 2))) * h)) * g)) * f + ((4) * g ^ 3))) * e + ((((((1) * m + (2)) * f +
    (((4) * m + (9)) * g + ((((-1 / 2)) * m + (-1)) * h))) * f + ((((3) * m + (14)) * g + (((-2)
    * m + (-2)) * h)) * g)) * f + (((9) * g + ((((-3 / 2)) * m + (-1)) * h)) * g ^ 2)) * f +
    ((2) * g ^ 4))) * e + ((((((((1 / 2)) * m + ((1 / 2))) * f + (((2) * m + ((5 / 2))) * g +
    ((((-1 / 2)) * m + ((-1 / 2))) * h))) * f + (((((5 / 2)) * m + ((9 / 2))) * g + (((-1) * m +
    ((-3 / 2))) * h)) * g)) * f + ((((1) * m + ((7 / 2))) * g + ((((-1 / 2)) * m + ((-3 / 2))) *
    h)) * g ^ 2)) * f + (((1) * g + (((-1 / 2)) * h)) * g ^ 3)) * f))) * d + ((((((((1 / 2)) * f
    + (((3 / 2)) * g)) * f + ((1) * g ^ 2)) * e + ((((((-1 / 2)) * m + (2)) * f + ((((-1 / 2)) *
    m + ((13 / 2))) * g)) * f + (((13 / 2)) * g ^ 2)) * f + ((2) * g ^ 3))) * e + (((((3) * f +
    (((1) * m + ((21 / 2))) * g + (((-1) * m) * h))) * f + ((((1) * m + (13)) * g + (((-3) * m)
    * h)) * g + ((((-1 / 2)) * m) * h ^ 2))) * f + (((((13 / 2)) * g + (((-2) * m) * h)) * g +
    ((((-1 / 2)) * m) * h ^ 2)) * g)) * f + ((1) * g ^ 4))) * e + (((((((1) * m + (2)) * f +
    ((((7 / 2)) * m + ((15 / 2))) * g + ((((-1 / 2)) * m) * h))) * f + ((((4) * m + ((21 / 2)))
    * g + (((-1) * m) * h)) * g)) * f + (((((3 / 2)) * m + ((13 / 2))) * g + ((((-1 / 2)) * m) *
    h)) * g ^ 2)) * f + (((3 / 2)) * g ^ 4)) * f)) * e + ((((((((1 / 2)) * m + ((1 / 2))) * f +
    ((((3 / 2)) * m + (2)) * g)) * f + ((((3 / 2)) * m + (3)) * g ^ 2)) * f + ((((1 / 2)) * m +
    (2)) * g ^ 3)) * f + (((1 / 2)) * g ^ 4)) * f ^ 2))

theorem ratio_identity1 (d e f g h v : ℝ) (hf : f ≠ 0) :
    2*f^2*frequency1 d e f g h (1+(e+g)*v/f) =
      entry10 d e f g h*(1-v)^2+
      2*entry11 d e f g h*v*(1-v)+entry12 d e f g h*v^2 := by
  unfold frequency1 entry10 entry11 entry12
  field_simp
  ring

/-- Complete frequency Bernstein expansion of the actual quadratic source. -/
theorem frequency_identity (d e f g h m u : ℝ) :
    q0 d e f g h m ((0)+((f)-(0))*u) =
      frequency0 d e f g h m*(1-u)^2+
      2*frequency1 d e f g h m*u*(1-u)+Right.frequency0 d e f g h m*u^2 := by
  unfold q0 q00 q01 q02 frequency0 frequency1 Right.frequency0
  ring

/-- Positivity on the complete closed frequency and ratio rectangle. -/
theorem positive {d e f g h m u : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h)
    (hm : 1 ≤ m) (hM : m ≤ (e+f+g)/f) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < q0 d e f g h m ((0)+((f)-(0))*u) := by
  let v := f*(m-1)/(e+g)
  have heg : 0 < e+g := add_pos he hg
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hf.le (sub_nonneg.mpr hm)) heg.le
  have hv1 : v ≤ 1 := by
    apply (div_le_one heg).mpr
    have hb := (le_div_iff₀ hf).mp hM
    nlinarith only [hb]
  have hm' : m = 1+(e+g)*v/f := by dsimp [v]; field_simp; ring
  have h0 : 0 < frequency0 d e f g h m := by
    have hp := ratio_block_pos (entry00_pos hd he hf hg hh hS)
      (entry01_pos hd he hf hg hh hS) (entry02_pos hd he hf hg hh hS) hv0 hv1
    rw [← ratio_identity0 d e f g h v (ne_of_gt hf), ← hm'] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2*f^2)).mp hp
  have h1 : 0 < frequency1 d e f g h m := by
    have hp := ratio_block_pos (entry10_pos hd he hf hg hh hS)
      (entry11_pos hd he hf hg hh hS) (entry12_pos hd he hf hg hh hS) hv0 hv1
    rw [← ratio_identity1 d e f g h v (ne_of_gt hf), ← hm'] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2*f^2)).mp hp
  have h2 : 0 < Right.frequency0 d e f g h m := by
    have hp := ratio_block_pos (Right.entry00_pos hd he hf hg hh hS)
      (Right.entry01_pos hd he hf hg hh hS) (Right.entry02_pos hd he hf hg hh hS) hv0 hv1
    rw [← Right.ratio_identity0 d e f g h v (ne_of_gt hf), ← hm'] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2*f^2)).mp hp
  rw [frequency_identity]
  exact ratio_block_pos h0 h1 h2 hu0 hu1

end MiddleLower
end
end SPR.N6.UpperInner
