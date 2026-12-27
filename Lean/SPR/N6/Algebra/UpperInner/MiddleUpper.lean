import SPR.N6.Algebra.UpperInner.Left

/-!
# Width bounds for the upper inner frequency band

Every identity and every coefficient sign below is checked by the Lean kernel.
The five gaps are strictly positive; the two width slacks may vanish.
-/
namespace SPR.N6.UpperInner
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace MiddleUpper

def entry10 (d e f g h : ℝ) : ℝ :=
  (((((-1) * g ^ 2) * f ^ 3) * e + (((-1) * g ^ 2) * f ^ 4)) * d + ((((((-1) * h) * f ^ 3) * e +
    ((((-1) * g + ((-4) * h)) * f + (((-4) * g + ((-5) * h)) * g)) * f ^ 3)) * e + ((((-2) * g +
    ((-5) * h)) * f + (((-6) * g + ((-8) * h)) * g)) * f ^ 4)) * e + ((((-1) * g + ((-2) * h)) *
    f + (((-2) * g + ((-3) * h)) * g)) * f ^ 5))) * d + ((((((((1) * f + ((3) * g + ((2) * h)))
    * f + (((2) * g + ((4) * h)) * g + ((2) * h ^ 2))) * f ^ 2) * e + (((((5) * f + ((16) * g +
    ((9) * h))) * f + (((13) * g + ((18) * h)) * g + ((7) * h ^ 2))) * f + ((((4) * g + ((8) *
    h)) * g + ((4) * h ^ 2)) * g)) * f ^ 2)) * e + ((((((9) * f + ((29) * g + ((14) * h))) * f +
    (((28) * g + ((34) * h)) * g + ((12) * h ^ 2))) * f + ((((13) * g + ((26) * h)) * g + ((13)
    * h ^ 2)) * g)) * f + ((((2) * g + ((4) * h)) * g + ((2) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e +
    ((((((7) * f + ((22) * g + ((9) * h))) * f + (((23) * g + ((26) * h)) * g + ((9) * h ^ 2)))
    * f + ((((12) * g + ((24) * h)) * g + ((12) * h ^ 2)) * g)) * f + ((((3) * g + ((6) * h)) *
    g + ((3) * h ^ 2)) * g ^ 2)) * f ^ 3)) * e + ((((((2) * f + ((6) * g + ((2) * h))) * f +
    (((6) * g + ((6) * h)) * g + ((2) * h ^ 2))) * f + ((((3) * g + ((6) * h)) * g + ((3) * h ^
    2)) * g)) * f + ((((1) * g + ((2) * h)) * g + ((1) * h ^ 2)) * g ^ 2)) * f ^ 4))

def entry10S (d e f g h : ℝ) : ℝ :=
  ((((18) * g + ((4) * h)) * f ^ 3) * e + ((((4) * f + ((24) * g + ((16) * h))) * f + ((7) * g ^
    2)) * f ^ 3)) * e + ((((8) * f + ((6) * g + ((16) * h))) * f + ((12) * g ^ 2)) * f ^ 4)

def entry10K (d e f g h : ℝ) : ℝ :=
  (((10) * g ^ 2) * f ^ 4) * d

/-- Restore the two width terms after checking the polynomial remainder. -/
theorem entry10_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h) :
    0 < entry10 d e f g h := by
  have hMS : 0 ≤ entry10S d e f g h := by unfold entry10S; positivity
  have hMK : 0 ≤ entry10K d e f g h := by unfold entry10K; positivity
  apply positive_of_slack_remainder (scale := 8) (by norm_num)
    (add_nonneg (mul_nonneg hS hMS) (mul_nonneg hK hMK))
  unfold entry10 entry10S entry10K secondSlack firstSlack
  ring_nf
  positivity

def entry11 (d e f g h : ℝ) : ℝ :=
  (((((((-1 / 2)) * g ^ 2) * f ^ 2) * e + (((((-3 / 2)) * g ^ 2) * f + (((-1 / 2)) * g ^ 3)) * f
    ^ 2)) * e + ((((-1) * g ^ 2) * f + (((-1 / 2)) * g ^ 3)) * f ^ 3)) * d + ((((((((-1 / 2)) *
    g + (((-3 / 2)) * h)) * f + (((-2) * g + (((-3 / 2)) * h)) * g)) * f ^ 2) * e + (((((-2) * g
    + ((-5) * h)) * f + ((((-15 / 2)) * g + (((-15 / 2)) * h)) * g)) * f + (((-2) * g + ((-1) *
    h)) * g ^ 2)) * f ^ 2)) * e + (((((((-5 / 2)) * g + (((-11 / 2)) * h)) * f + (((-8) * g +
    (((-19 / 2)) * h)) * g)) * f + (((-3) * g + (((-3 / 2)) * h)) * g ^ 2)) * f + ((((1 / 2)) *
    h) * g ^ 3)) * f ^ 2)) * e + ((((((-1) * g + ((-2) * h)) * f + ((((-5 / 2)) * g + (((-7 /
    2)) * h)) * g)) * f + (((-1) * g + (((-1 / 2)) * h)) * g ^ 2)) * f + ((((1 / 2)) * h) * g ^
    3)) * f ^ 3))) * d + (((((((((3 / 2)) * f + (((9 / 2)) * g + ((3) * h))) * f + (((2) * g +
    ((4) * h)) * g + ((2) * h ^ 2))) * f ^ 2) * e + ((((((13 / 2)) * f + (((41 / 2)) * g + (((23
    / 2)) * h))) * f + ((((31 / 2)) * g + ((22) * h)) * g + (((17 / 2)) * h ^ 2))) * f + ((((4)
    * g + ((10) * h)) * g + (((11 / 2)) * h ^ 2)) * g)) * f ^ 2)) * e + (((((((21 / 2)) * f +
    ((34) * g + ((16) * h))) * f + (((33) * g + (((81 / 2)) * h)) * g + ((14) * h ^ 2))) * f +
    (((((27 / 2)) * g + (((63 / 2)) * h)) * g + (((33 / 2)) * h ^ 2)) * g)) * f + ((((2) * g +
    ((6) * h)) * g + (((7 / 2)) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e + (((((((15 / 2)) * f + (((49
    / 2)) * g + (((19 / 2)) * h))) * f + ((((53 / 2)) * g + ((29) * h)) * g + (((19 / 2)) * h ^
    2))) * f + (((((25 / 2)) * g + (((57 / 2)) * h)) * g + (((29 / 2)) * h ^ 2)) * g)) * f +
    (((((5 / 2)) * g + (((17 / 2)) * h)) * g + ((5) * h ^ 2)) * g ^ 2)) * f ^ 3)) * e + ((((((2)
    * f + (((13 / 2)) * g + ((2) * h))) * f + (((7) * g + (((13 / 2)) * h)) * g + ((2) * h ^
    2))) * f + ((((3) * g + ((7) * h)) * g + (((7 / 2)) * h ^ 2)) * g)) * f + (((((1 / 2)) * g +
    (((5 / 2)) * h)) * g + (((3 / 2)) * h ^ 2)) * g ^ 2)) * f ^ 4))

def entry11S (d e f g h : ℝ) : ℝ :=
  (((((24) * g) * f ^ 2) * e + ((((108) * g + ((24) * h)) * f + ((20) * g ^ 2)) * f ^ 2)) * e +
    (((((28) * f + ((112) * g + ((80) * h))) * f + ((66) * g ^ 2)) * f + ((22) * g ^ 3)) * f ^
    2)) * e + (((((32) * f + ((26) * g + ((60) * h))) * f + ((72) * g ^ 2)) * f + ((15) * g ^
    3)) * f ^ 3)

def entry11K (d e f g h : ℝ) : ℝ :=
  (((54) * g ^ 2) * f ^ 4) * d

/-- Restore the two width terms after checking the polynomial remainder. -/
theorem entry11_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h) :
    0 < entry11 d e f g h := by
  have hMS : 0 ≤ entry11S d e f g h := by unfold entry11S; positivity
  have hMK : 0 ≤ entry11K d e f g h := by unfold entry11K; positivity
  apply positive_of_slack_remainder (scale := 32) (by norm_num)
    (add_nonneg (mul_nonneg hS hMS) (mul_nonneg hK hMK))
  unfold entry11 entry11S entry11K secondSlack firstSlack
  ring_nf
  positivity

def entry12 (d e f g h : ℝ) : ℝ :=
  ((((((-1) * g ^ 2) * f ^ 2) * e + ((((-2) * g ^ 2) * f + ((-1) * g ^ 3)) * f ^ 2)) * e +
    ((((-1) * g ^ 2) * f + ((-1) * g ^ 3)) * f ^ 3)) * d + (((((((-1) * g + ((-2) * h)) * f +
    (((-4) * g + ((-3) * h)) * g)) * f ^ 2) * e + (((((-3) * g + ((-6) * h)) * f + (((-11) * g +
    ((-10) * h)) * g)) * f + (((-4) * g + ((-2) * h)) * g ^ 2)) * f ^ 2)) * e + ((((((-3) * g +
    ((-6) * h)) * f + (((-10) * g + ((-11) * h)) * g)) * f + (((-6) * g + ((-3) * h)) * g ^ 2))
    * f + (((1) * h) * g ^ 3)) * f ^ 2)) * e + ((((((-1) * g + ((-2) * h)) * f + (((-3) * g +
    ((-4) * h)) * g)) * f + (((-2) * g + ((-1) * h)) * g ^ 2)) * f + (((1) * h) * g ^ 3)) * f ^
    3))) * d + ((((((((2) * f + ((6) * g + ((4) * h))) * f + (((2) * g + ((4) * h)) * g + ((2) *
    h ^ 2))) * f ^ 2) * e + (((((8) * f + ((25) * g + ((14) * h))) * f + (((18) * g + ((26) *
    h)) * g + ((10) * h ^ 2))) * f + ((((4) * g + ((12) * h)) * g + ((7) * h ^ 2)) * g)) * f ^
    2)) * e + ((((((12) * f + ((39) * g + ((18) * h))) * f + (((38) * g + ((47) * h)) * g +
    ((16) * h ^ 2))) * f + ((((14) * g + ((37) * h)) * g + ((20) * h ^ 2)) * g)) * f + ((((2) *
    g + ((8) * h)) * g + ((5) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e + ((((((8) * f + ((27) * g +
    ((10) * h))) * f + (((30) * g + ((32) * h)) * g + ((10) * h ^ 2))) * f + ((((13) * g + ((33)
    * h)) * g + ((17) * h ^ 2)) * g)) * f + ((((2) * g + ((11) * h)) * g + ((7) * h ^ 2)) * g ^
    2)) * f ^ 3)) * e + ((((((2) * f + ((7) * g + ((2) * h))) * f + (((8) * g + ((7) * h)) * g +
    ((2) * h ^ 2))) * f + ((((3) * g + ((8) * h)) * g + ((4) * h ^ 2)) * g)) * f + ((((3) * h) *
    g + ((2) * h ^ 2)) * g ^ 2)) * f ^ 4))

def entry12S (d e f g h : ℝ) : ℝ :=
  (((8) * g ^ 2) * f ^ 3) * d + ((((((12) * g) * f ^ 2) * e + ((((36) * g + ((8) * h)) * f +
    ((10) * g ^ 2)) * f ^ 2)) * e + (((((24) * f + ((32) * g + ((24) * h))) * f + ((34) * g ^
    2)) * f + ((11) * g ^ 3)) * f ^ 2)) * e + ((((8) * f + ((32) * g)) * f + ((24) * g ^ 2)) * f
    ^ 4))

def entry12K (d e f g h : ℝ) : ℝ :=
  (((((8) * g ^ 2) * f + ((14) * g ^ 3)) * f ^ 2) * e) * d

/-- Restore the two width terms after checking the polynomial remainder. -/
theorem entry12_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h) :
    0 < entry12 d e f g h := by
  have hMS : 0 ≤ entry12S d e f g h := by unfold entry12S; positivity
  have hMK : 0 ≤ entry12K d e f g h := by unfold entry12K; positivity
  apply positive_of_slack_remainder (scale := 8) (by norm_num)
    (add_nonneg (mul_nonneg hS hMS) (mul_nonneg hK hMK))
  unfold entry12 entry12S entry12K secondSlack firstSlack
  ring_nf
  positivity

def entry20 (d e f g h : ℝ) : ℝ :=
  ((((((-2) * g + ((-2) * h)) * g) * f ^ 3) * e + ((((-4) * g + ((-4) * h)) * g) * f ^ 4)) * e +
    ((((-2) * g + ((-2) * h)) * g) * f ^ 5)) * d + ((((((((2) * g + ((2) * h)) * f + (((2) * g +
    ((4) * h)) * g + ((2) * h ^ 2))) * f ^ 2) * e + (((((10) * g + ((10) * h)) * f + (((12) * g
    + ((20) * h)) * g + ((8) * h ^ 2))) * f + ((((4) * g + ((8) * h)) * g + ((4) * h ^ 2)) * g))
    * f ^ 2)) * e + ((((((18) * g + ((18) * h)) * f + (((26) * g + ((40) * h)) * g + ((14) * h ^
    2))) * f + ((((14) * g + ((28) * h)) * g + ((14) * h ^ 2)) * g)) * f + ((((2) * g + ((4) *
    h)) * g + ((2) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e + ((((((14) * g + ((14) * h)) * f + (((24)
    * g + ((36) * h)) * g + ((12) * h ^ 2))) * f + ((((16) * g + ((32) * h)) * g + ((16) * h ^
    2)) * g)) * f + ((((4) * g + ((8) * h)) * g + ((4) * h ^ 2)) * g ^ 2)) * f ^ 3)) * e +
    ((((((4) * g + ((4) * h)) * f + (((8) * g + ((12) * h)) * g + ((4) * h ^ 2))) * f + ((((6) *
    g + ((12) * h)) * g + ((6) * h ^ 2)) * g)) * f + ((((2) * g + ((4) * h)) * g + ((2) * h ^
    2)) * g ^ 2)) * f ^ 4))

def entry20S (d e f g h : ℝ) : ℝ :=
  ((((2) * g) * f ^ 3) * e + ((((4) * g) * f + ((1) * g ^ 2)) * f ^ 3)) * e + ((((2) * g) * f +
    ((2) * g ^ 2)) * f ^ 4)

def entry20K (d e f g h : ℝ) : ℝ :=
  (((2) * g ^ 2) * f ^ 4) * d

/-- Restore the two width terms after checking the polynomial remainder. -/
theorem entry20_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h) :
    0 < entry20 d e f g h := by
  have hMS : 0 ≤ entry20S d e f g h := by unfold entry20S; positivity
  have hMK : 0 ≤ entry20K d e f g h := by unfold entry20K; positivity
  apply positive_of_slack_remainder (scale := 2) (by norm_num)
    (add_nonneg (mul_nonneg hS hMS) (mul_nonneg hK hMK))
  unfold entry20 entry20S entry20K secondSlack firstSlack
  ring_nf
  positivity

def entry21 (d e f g h : ℝ) : ℝ :=
  (((((((-1) * g + ((-1) * h)) * g) * f ^ 2) * e + (((((-4) * g + ((-4) * h)) * g) * f + (((-1)
    * g + ((-1) * h)) * g ^ 2)) * f ^ 2)) * e + (((((-5) * g + ((-5) * h)) * g) * f + (((-2) * g
    + ((-2) * h)) * g ^ 2)) * f ^ 3)) * e + (((((-2) * g + ((-2) * h)) * g) * f + (((-1) * g +
    ((-1) * h)) * g ^ 2)) * f ^ 4)) * d + ((((((((3) * g + ((3) * h)) * f + (((2) * g + ((4) *
    h)) * g + ((2) * h ^ 2))) * f ^ 2) * e + (((((13) * g + ((13) * h)) * f + (((14) * g + ((23)
    * h)) * g + ((9) * h ^ 2))) * f + ((((4) * g + ((9) * h)) * g + ((5) * h ^ 2)) * g)) * f ^
    2)) * e + ((((((21) * g + ((21) * h)) * f + (((31) * g + ((47) * h)) * g + ((16) * h ^ 2)))
    * f + ((((15) * g + ((32) * h)) * g + ((17) * h ^ 2)) * g)) * f + ((((2) * g + ((5) * h)) *
    g + ((3) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e + ((((((15) * g + ((15) * h)) * f + (((28) * g +
    ((41) * h)) * g + ((13) * h ^ 2))) * f + ((((18) * g + ((37) * h)) * g + ((19) * h ^ 2)) *
    g)) * f + ((((4) * g + ((10) * h)) * g + ((6) * h ^ 2)) * g ^ 2)) * f ^ 3)) * e + ((((((4) *
    g + ((4) * h)) * f + (((9) * g + ((13) * h)) * g + ((4) * h ^ 2))) * f + ((((7) * g + ((14)
    * h)) * g + ((7) * h ^ 2)) * g)) * f + ((((2) * g + ((5) * h)) * g + ((3) * h ^ 2)) * g ^
    2)) * f ^ 4))

def entry21S (d e f g h : ℝ) : ℝ :=
  (((((4) * g) * f ^ 2) * e + ((((32) * g) * f + (((6) * g + ((4) * h)) * g)) * f ^ 2)) * e +
    (((((40) * g) * f + ((16) * g ^ 2)) * f + ((5) * g ^ 3)) * f ^ 2)) * e + (((((16) * g) * f +
    ((20) * g ^ 2)) * f + ((8) * g ^ 3)) * f ^ 3)

def entry21K (d e f g h : ℝ) : ℝ :=
  (((16) * g ^ 2) * f ^ 4) * d

/-- Restore the two width terms after checking the polynomial remainder. -/
theorem entry21_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h) :
    0 < entry21 d e f g h := by
  have hMS : 0 ≤ entry21S d e f g h := by unfold entry21S; positivity
  have hMK : 0 ≤ entry21K d e f g h := by unfold entry21K; positivity
  apply positive_of_slack_remainder (scale := 16) (by norm_num)
    (add_nonneg (mul_nonneg hS hMS) (mul_nonneg hK hMK))
  unfold entry21 entry21S entry21K secondSlack firstSlack
  ring_nf
  positivity

def entry22 (d e f g h : ℝ) : ℝ :=
  (((((((-2) * g + ((-2) * h)) * g) * f ^ 2) * e + (((((-6) * g + ((-6) * h)) * g) * f + (((-2)
    * g + ((-2) * h)) * g ^ 2)) * f ^ 2)) * e + (((((-6) * g + ((-6) * h)) * g) * f + (((-4) * g
    + ((-4) * h)) * g ^ 2)) * f ^ 3)) * e + (((((-2) * g + ((-2) * h)) * g) * f + (((-2) * g +
    ((-2) * h)) * g ^ 2)) * f ^ 4)) * d + ((((((((4) * g + ((4) * h)) * f + (((2) * g + ((4) *
    h)) * g + ((2) * h ^ 2))) * f ^ 2) * e + (((((16) * g + ((16) * h)) * f + (((16) * g + ((26)
    * h)) * g + ((10) * h ^ 2))) * f + ((((4) * g + ((10) * h)) * g + ((6) * h ^ 2)) * g)) * f ^
    2)) * e + ((((((24) * g + ((24) * h)) * f + (((36) * g + ((54) * h)) * g + ((18) * h ^ 2)))
    * f + ((((16) * g + ((36) * h)) * g + ((20) * h ^ 2)) * g)) * f + ((((2) * g + ((6) * h)) *
    g + ((4) * h ^ 2)) * g ^ 2)) * f ^ 2)) * e + ((((((16) * g + ((16) * h)) * f + (((32) * g +
    ((46) * h)) * g + ((14) * h ^ 2))) * f + ((((20) * g + ((42) * h)) * g + ((22) * h ^ 2)) *
    g)) * f + ((((4) * g + ((12) * h)) * g + ((8) * h ^ 2)) * g ^ 2)) * f ^ 3)) * e + ((((((4) *
    g + ((4) * h)) * f + (((10) * g + ((14) * h)) * g + ((4) * h ^ 2))) * f + ((((8) * g + ((16)
    * h)) * g + ((8) * h ^ 2)) * g)) * f + ((((2) * g + ((6) * h)) * g + ((4) * h ^ 2)) * g ^
    2)) * f ^ 4))

def entry22S (d e f g h : ℝ) : ℝ :=
  (((((4) * g) * f ^ 2) * e + ((((20) * g) * f + (((6) * g + ((4) * h)) * g)) * f ^ 2)) * e +
    (((((16) * g) * f + (((14) * g + ((4) * h)) * g)) * f + ((5) * g ^ 3)) * f ^ 2)) * e +
    (((((8) * g) * f + (((16) * g + ((8) * h)) * g)) * f + ((9) * g ^ 3)) * f ^ 3)

def entry22K (d e f g h : ℝ) : ℝ :=
  (((8) * g ^ 2) * f ^ 4) * d

/-- Restore the two width terms after checking the polynomial remainder. -/
theorem entry22_pos {d e f g h : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h) :
    0 < entry22 d e f g h := by
  have hMS : 0 ≤ entry22S d e f g h := by unfold entry22S; positivity
  have hMK : 0 ≤ entry22K d e f g h := by unfold entry22K; positivity
  apply positive_of_slack_remainder (scale := 8) (by norm_num)
    (add_nonneg (mul_nonneg hS hMS) (mul_nonneg hK hMK))
  unfold entry22 entry22S entry22K secondSlack firstSlack
  ring_nf
  positivity

def frequency1 (d e f g h m : ℝ) : ℝ :=
  (((((((-1 / 2)) * m) * g ^ 2) * f) * e + (((((-1 / 2)) * m) * g ^ 2) * f ^ 2)) * d + (((((((-1
    / 2)) * h) * f) * e + ((((((-1 / 2)) * m) * g + ((((-1 / 2)) * m + ((-3 / 2))) * h)) * f +
    ((((-2) * m) * g + ((((-3 / 2)) * m + (-1)) * h)) * g)) * f)) * e + ((((((-1) * m) * g +
    (((-1) * m + ((-3 / 2))) * h)) * f + ((((-3) * m) * g + (((-2) * m + (-2)) * h)) * g)) * f +
    (((((1 / 2)) * m + ((-1 / 2))) * h) * g ^ 2)) * f)) * e + (((((((-1 / 2)) * m) * g + ((((-1
    / 2)) * m + ((-1 / 2))) * h)) * f + ((((-1) * m) * g + ((((-1 / 2)) * m + (-1)) * h)) * g))
    * f + (((((1 / 2)) * m + ((-1 / 2))) * h) * g ^ 2)) * f ^ 2))) * d + ((((((((1 / 2)) * f +
    (((3 / 2)) * g + ((1) * h))) * f + (((1) * g + ((2) * h)) * g + ((1) * h ^ 2))) * e +
    ((((((1 / 2)) * m + (2)) * f + ((((3 / 2)) * m + ((13 / 2))) * g + (((1) * m + ((7 / 2))) *
    h))) * f + ((((13 / 2)) * g + ((9) * h)) * g + (((7 / 2)) * h ^ 2))) * f + ((((2) * g + ((4)
    * h)) * g + ((2) * h ^ 2)) * g))) * e + (((((((3 / 2)) * m + (3)) * f + (((4) * m + ((21 /
    2))) * g + ((((5 / 2)) * m + ((9 / 2))) * h))) * f + ((((1) * m + (13)) * g + (((3) * m +
    (14)) * h)) * g + ((((3 / 2)) * m + ((9 / 2))) * h ^ 2))) * f + (((((13 / 2)) * g + (((2) *
    m + (11)) * h)) * g + ((((3 / 2)) * m + (5)) * h ^ 2)) * g)) * f + ((((1) * g + ((2) * h)) *
    g + ((1) * h ^ 2)) * g ^ 2))) * e + ((((((((3 / 2)) * m + (2)) * f + ((((7 / 2)) * m + ((15
    / 2))) * g + (((2) * m + ((5 / 2))) * h))) * f + ((((1) * m + ((21 / 2))) * g + (((4) * m +
    (9)) * h)) * g + (((2) * m + ((5 / 2))) * h ^ 2))) * f + ((((((-1 / 2)) * m + ((13 / 2))) *
    g + ((((5 / 2)) * m + ((19 / 2))) * h)) * g + (((2) * m + (4)) * h ^ 2)) * g)) * f + (((((3
    / 2)) * g + ((3) * h)) * g + (((3 / 2)) * h ^ 2)) * g ^ 2)) * f)) * e + ((((((((1 / 2)) * m
    + ((1 / 2))) * f + (((1) * m + (2)) * g + ((((1 / 2)) * m + ((1 / 2))) * h))) * f + (((3) *
    g + (((1) * m + (2)) * h)) * g + ((((1 / 2)) * m + ((1 / 2))) * h ^ 2))) * f + ((((((-1 /
    2)) * m + (2)) * g + ((((1 / 2)) * m + ((5 / 2))) * h)) * g + ((((1 / 2)) * m + (1)) * h ^
    2)) * g)) * f + (((((1 / 2)) * g + ((1) * h)) * g + (((1 / 2)) * h ^ 2)) * g ^ 2)) * f ^ 2))

theorem ratio_identity1 (d e f g h v : ℝ) (hf : f ≠ 0) :
    2*f^2*frequency1 d e f g h (1+(e+g)*v/f) =
      entry10 d e f g h*(1-v)^2+
      2*entry11 d e f g h*v*(1-v)+entry12 d e f g h*v^2 := by
  unfold frequency1 entry10 entry11 entry12
  field_simp
  ring

def frequency2 (d e f g h m : ℝ) : ℝ :=
  (((((((-1) * m) * g + (((-1) * m) * h)) * g) * f) * e + (((((-2) * m) * g + (((-2) * m) * h))
    * g) * f ^ 2)) * e + (((((-1) * m) * g + (((-1) * m) * h)) * g) * f ^ 3)) * d + (((((((1) *
    g + ((1) * h)) * f + (((1) * g + ((2) * h)) * g + ((1) * h ^ 2))) * e + (((((1) * m + (4)) *
    g + (((1) * m + (4)) * h)) * f + (((6) * g + ((10) * h)) * g + ((4) * h ^ 2))) * f + ((((2)
    * g + ((4) * h)) * g + ((2) * h ^ 2)) * g))) * e + ((((((3) * m + (6)) * g + (((3) * m +
    (6)) * h)) * f + ((((1) * m + (12)) * g + (((2) * m + (18)) * h)) * g + (((1) * m + (6)) * h
    ^ 2))) * f + ((((7) * g + (((1) * m + (13)) * h)) * g + (((1) * m + (6)) * h ^ 2)) * g)) * f
    + ((((1) * g + ((2) * h)) * g + ((1) * h ^ 2)) * g ^ 2))) * e + (((((((3) * m + (4)) * g +
    (((3) * m + (4)) * h)) * f + ((((2) * m + (10)) * g + (((4) * m + (14)) * h)) * g + (((2) *
    m + (4)) * h ^ 2))) * f + ((((8) * g + (((2) * m + (14)) * h)) * g + (((2) * m + (6)) * h ^
    2)) * g)) * f + ((((2) * g + ((4) * h)) * g + ((2) * h ^ 2)) * g ^ 2)) * f)) * e + (((((((1)
    * m + (1)) * g + (((1) * m + (1)) * h)) * f + ((((1) * m + (3)) * g + (((2) * m + (4)) * h))
    * g + (((1) * m + (1)) * h ^ 2))) * f + ((((3) * g + (((1) * m + (5)) * h)) * g + (((1) * m
    + (2)) * h ^ 2)) * g)) * f + ((((1) * g + ((2) * h)) * g + ((1) * h ^ 2)) * g ^ 2)) * f ^
    2))

theorem ratio_identity2 (d e f g h v : ℝ) (hf : f ≠ 0) :
    2*f^2*frequency2 d e f g h (1+(e+g)*v/f) =
      entry20 d e f g h*(1-v)^2+
      2*entry21 d e f g h*v*(1-v)+entry22 d e f g h*v^2 := by
  unfold frequency2 entry20 entry21 entry22
  field_simp
  ring

/-- Complete frequency Bernstein expansion of the actual quadratic source. -/
theorem frequency_identity (d e f g h m u : ℝ) :
    q1 d e f g h m ((0)+((f)-(0))*u) =
      Left.frequency2 d e f g h m*(1-u)^2+
      2*frequency1 d e f g h m*u*(1-u)+frequency2 d e f g h m*u^2 := by
  unfold q1 q10 q11 q12 Left.frequency2 frequency1 frequency2
  ring

/-- Positivity on the complete closed frequency and ratio rectangle. -/
theorem positive {d e f g h m u : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hS : 0 ≤ secondSlack d e f g h) (hK : 0 ≤ firstSlack d f h)
    (hm : 1 ≤ m) (hM : m ≤ (e+f+g)/f) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < q1 d e f g h m ((0)+((f)-(0))*u) := by
  let v := f*(m-1)/(e+g)
  have heg : 0 < e+g := add_pos he hg
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hf.le (sub_nonneg.mpr hm)) heg.le
  have hv1 : v ≤ 1 := by
    apply (div_le_one heg).mpr
    have hb := (le_div_iff₀ hf).mp hM
    nlinarith only [hb]
  have hm' : m = 1+(e+g)*v/f := by dsimp [v]; field_simp; ring
  have h0 : 0 < Left.frequency2 d e f g h m := by
    have hp := ratio_block_pos (Left.entry20_pos hd he hf hg hh hS)
      (Left.entry21_pos hd he hf hg hh hS) (Left.entry22_pos hd he hf hg hh hS) hv0 hv1
    rw [← Left.ratio_identity2 d e f g h v (ne_of_gt hf), ← hm'] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2*f^2)).mp hp
  have h1 : 0 < frequency1 d e f g h m := by
    have hp := ratio_block_pos (entry10_pos hd he hf hg hh hS hK)
      (entry11_pos hd he hf hg hh hS hK) (entry12_pos hd he hf hg hh hS hK) hv0 hv1
    rw [← ratio_identity1 d e f g h v (ne_of_gt hf), ← hm'] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2*f^2)).mp hp
  have h2 : 0 < frequency2 d e f g h m := by
    have hp := ratio_block_pos (entry20_pos hd he hf hg hh hS hK)
      (entry21_pos hd he hf hg hh hS hK) (entry22_pos hd he hf hg hh hS hK) hv0 hv1
    rw [← ratio_identity2 d e f g h v (ne_of_gt hf), ← hm'] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2*f^2)).mp hp
  rw [frequency_identity]
  exact ratio_block_pos h0 h1 h2 hu0 hu1

end MiddleUpper
end
end SPR.N6.UpperInner
