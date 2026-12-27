import SPR.N8.Certificate.Tree

/-!
# The two scalar targets for a change of corner

Separate the two slope contributions with first-order width jets.
The large-ratio target evaluates the missing sum at T + Π/T.
The small-ratio target contains the cost paid at the third true upper root.
-/

namespace SPR.N8.Back

noncomputable section

def forward (A T H L X R : ℝ) := H+L+A+3+(R-1)-2*T-2*X

def backward (A T H L X R : ℝ) := 1/H+1/L+1/A+3-(R-1)/R-2/T-2/X

/-- The price when the coefficient of B+S allows a direct lower bound. -/
def high (A T H L X Y R π s : ℝ) :=
  (s - 1) * (T + π / T) + s * π * backward A T H L X R - forward A T H L X R
    -(1 - Y) * (L - Y) / Y * (1 - π / T / Y)

/-- Price obtained by eliminating the sum using both tests of the quartic. -/
def low (A T H L X Y R p q π e s a : ℝ) :=
  let j := 1/A
  let N := j*(π*backward A T H L X R-forward A T H L X R-2*(Y+e)*(1/s-1))
  let U := j*(Y+2*e-π/Y-forward A T H L X R)
  let D := (p-j*Y)*(Y-R/p/Y)*(1-q)
  (p - j * L) * (N - D) - (1 - Y) * (a - j) * (1 - e) * (p - j * Y)
    -(L - Y) / Y * ((a - j * Y) * U + j * a * (1 - Y) ^ 2 * (1 - e))

/-- Static table order. -/
def point (A w c u v r m f : ℝ) : ℕ → ℝ
  | 0 => A
  | 1 => w
  | 2 => c
  | 3 => u
  | 4 => v
  | 5 => r
  | 6 => m
  | 7 => f
  | _ => 1

theorem point_ge {A w c u v r m f : ℝ} (ha : 1 ≤ A) (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hr : 1 ≤ r) (hm : 1 ≤ m) (hf : 1 ≤ f) :
    ∀ i, 1 ≤ point A w c u v r m f i := by
  rintro (_|_|_|_|_|_|_|_|i)
  · exact ha
  · exact hw
  · exact hc
  · exact hu
  · exact hv
  · exact hr
  · exact hm
  · exact hf
  · exact le_rfl

end
end SPR.N8.Back
