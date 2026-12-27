import Mathlib.Tactic

/-!
# One-sided rational bounds with natural-number arithmetic

Fractions are not cancelled. The two cross-multiplied relations also
make sense at a zero denominator. A final comparison requires two
positive denominators. Subtraction represents the positive part.
-/

namespace SPR.N8.Certificate.Grid

/-- Unsimplified nonnegative rational coordinates. -/
structure Fr where
  n : ℕ
  d : ℕ

namespace Fr

instance (k : ℕ) : OfNat Fr k := ⟨⟨k,1⟩⟩
instance : Add Fr := ⟨fun a b => ⟨a.n*b.d+b.n*a.d,a.d*b.d⟩⟩
instance : Sub Fr := ⟨fun a b => ⟨a.n*b.d-b.n*a.d,a.d*b.d⟩⟩
instance : Mul Fr := ⟨fun a b => ⟨a.n*b.n,a.d*b.d⟩⟩
instance : Div Fr := ⟨fun a b => ⟨a.n*b.d,a.d*b.n⟩⟩
instance : Pow Fr ℕ := ⟨fun a k => ⟨a.n^k,a.d^k⟩⟩

def le (a b : Fr) : Bool := decide (a.n*b.d ≤ b.n*a.d)
def valid (a b : Fr) : Bool := decide (0 < a.d*b.d) && a.le b
def lower (a b : Fr) := if a.le b then b else a
def upper (a b : Fr) := if a.le b then a else b

end Fr

/-- Cross-multiplied lower bound. -/
structure Lo (a : Fr) (x : ℝ) : Prop where
  nn : 0 ≤ x
  le : (a.n:ℝ) ≤ x*a.d

/-- Cross-multiplied upper bound. -/
structure Hi (a : Fr) (x : ℝ) : Prop where
  nn : 0 ≤ x
  le : x*a.d ≤ a.n

variable {a b : Fr} {x y : ℝ}

theorem Lo.nat (k : ℕ) : Lo (OfNat.ofNat k) (k : ℝ) :=
  ⟨Nat.cast_nonneg _,by change (k : ℝ) ≤ k * (1 : ℕ); simp⟩

theorem Hi.nat (k : ℕ) : Hi (OfNat.ofNat k) (k : ℝ) :=
  ⟨Nat.cast_nonneg _,by change (k : ℝ) * (1 : ℕ) ≤ k; simp⟩

theorem Lo.weaken (h : Lo a x) (he : x ≤ y) : Lo a y :=
  ⟨h.nn.trans he,h.le.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem Hi.weaken (h : Hi a x) (hy : 0 ≤ y) (he : y ≤ x) : Hi a y :=
  ⟨hy,(mul_le_mul_of_nonneg_right he (by positivity)).trans h.le⟩

theorem Lo.add (h : Lo a x) (k : Lo b y) : Lo (a + b) (x + y) := by
  refine ⟨add_nonneg h.nn k.nn,?_⟩
  change ((a.n*b.d+b.n*a.d:ℕ):ℝ) ≤ (x+y)*(↑(a.d*b.d):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) b.d),
    mul_le_mul_of_nonneg_right k.le (Nat.cast_nonneg (α := ℝ) a.d)]

theorem Hi.add (h : Hi a x) (k : Hi b y) : Hi (a + b) (x + y) := by
  refine ⟨add_nonneg h.nn k.nn,?_⟩
  change (x+y)*(↑(a.d*b.d):ℝ) ≤ ((a.n*b.d+b.n*a.d:ℕ):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) b.d),
    mul_le_mul_of_nonneg_right k.le (Nat.cast_nonneg (α := ℝ) a.d)]

theorem Lo.mul (h : Lo a x) (k : Lo b y) : Lo (a * b) (x * y) := by
  refine ⟨mul_nonneg h.nn k.nn,?_⟩
  change ((a.n*b.n:ℕ):ℝ) ≤ (x*y)*(↑(a.d*b.d):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm x]
  exact mul_le_mul h.le k.le (by positivity) (mul_nonneg h.nn (by positivity))

theorem Hi.mul (h : Hi a x) (k : Hi b y) : Hi (a * b) (x * y) := by
  refine ⟨mul_nonneg h.nn k.nn,?_⟩
  change (x*y)*(↑(a.d*b.d):ℝ) ≤ ((a.n*b.n:ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm x]
  exact mul_le_mul h.le k.le (mul_nonneg k.nn (by positivity)) (by positivity)

theorem Lo.pow (h : Lo a x) (i : ℕ) : Lo (a ^ i) (x ^ i) := by
  refine ⟨pow_nonneg h.nn i,?_⟩
  change ((a.n^i:ℕ):ℝ) ≤ x^i*↑(a.d^i)
  rw [Nat.cast_pow,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h.le i

theorem Hi.pow (h : Hi a x) (i : ℕ) : Hi (a ^ i) (x ^ i) := by
  refine ⟨pow_nonneg h.nn i,?_⟩
  change x^i*↑(a.d^i) ≤ ((a.n^i:ℕ):ℝ)
  rw [Nat.cast_pow,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg h.nn (by positivity)) h.le i

theorem Hi.check (h : Hi a x) (k : Lo b y) (he : a.valid b = true) : x ≤ y := by
  simp only [Fr.valid,Fr.le,Bool.and_eq_true,decide_eq_true_eq] at he
  have hp : (0:ℝ) < a.d*(b.d:ℝ) := by exact_mod_cast he.1
  have ht : (a.n:ℝ)*b.d ≤ b.n*(a.d:ℝ) := by exact_mod_cast he.2
  apply le_of_mul_le_mul_right _ hp
  linarith only [ht,mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) b.d),
    mul_le_mul_of_nonneg_right k.le (Nat.cast_nonneg (α := ℝ) a.d)]

end SPR.N8.Certificate.Grid
