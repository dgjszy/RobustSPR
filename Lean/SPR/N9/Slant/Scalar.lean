import SPR.N8.Slope.Scalar

/-!
# A tilted support and two bounds for the same second divided difference
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)


def support (t w i : ℝ) :=
  (9 * (t - w) ^ 2 + 12 * (2 * t + w) * (t - i) - (2 * t + 4 * w) ^ 2) / 36

def early (h t n x w k D : ℝ) :=
  36 * ((2 * (n * x) - (n + x) - h * (n * x)) - D + M h n x D)-
    36 * (1 - h) * k * (M h n x D - k)+
    big h n x * (9 * (t - w) ^ 2 + 12 * (2 * t + w) * t - (2 * t + 4 * w) ^ 2)

def fee (h t n x w k : ℝ) :=
  12 * (2 * t + w) * big h n x + 36 * (1 + (n + x) + h * (n * x) - (1 - h) * k)

def total (h t n x w k D : ℝ) :=
  early h t n x w k D * gain t n x w k + late h t n x w k D * fee h t n x w k

def priceD (h t : ℝ) := 6 - 8 * (h * t) + 3 * (h * t) ^ 2

def H₂ (h t b : ℝ) :=
  coeff h t + (3 * coeff h t - 1) * b + priceD h t * b ^ 2

def L₂ (h t b c Δ : ℝ) :=
  t ^ 3 * (3 - h * t + 3 * b * (2 - h * t)) - t ^ 2 * (2 * b + h * t) * Δ +
    priceD h t * (1 + b) * c

def H₃ (h t : ℝ) := 1 + (1 - h * t) * coeff h t

def L₃ (h t Δ : ℝ) :=
  t ^ 2 * (coeff h t + 3 - h * t) + t * Δ * ((1 - h * t) * (3 - h * t) - 1)

def H (h t b f : ℝ) := 3 * t * H₂ h t b + f * H₃ h t
def L (h t b f n x w : ℝ) :=
  3 * L₂ h t b (cost h n x w) (delta h n x) + f * L₃ h t (delta h n x)
def tilt (u t a : ℝ) :=
  (1 - t) * (4 * (1 - u) ^ 2 + 3 * u * (1 - u) + a * u ^ 2) + t * (1 - u) ^ 2

end
end SPR.N9.Slant

