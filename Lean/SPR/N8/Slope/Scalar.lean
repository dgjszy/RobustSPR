import Mathlib.Tactic

/-!
# The two affine inequalities and their common slope
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

def big (h n x : ℝ) := (1+h*n)*(1+h*x)
def delta (h n x : ℝ) := 1-(1-h)*(n+x+h*(n*x))
def coeff (h t : ℝ) := 3-3*h*t+(h*t)^2
def cost (h n x w : ℝ) := n*x+w*(n*x-(n+x)-h*(n*x))
def H (h t w : ℝ) := coeff h t+t*(2-h*t)+(3-2*h*t)*w
def L (h t n x w : ℝ) :=
  (t * (3 - h * t) + t ^ 2) * delta h n x + (3 - 2 * h * t) * cost h n x w
def M (h n x D : ℝ) := 2*(n+x)+delta h n x+h*D

def early (h t n x w k D : ℝ) :=
  4 * (2 * (n * x) - (n + x) - h * (n * x) - D + M h n x D)-
    4 * (1 - h) * k * (M h n x D - k) + big h n x * (t - w) * (t + 3 * w)
def fee (h n x w k : ℝ) :=
  4 * (w * big h n x + 1 + (n + x) + h * (n * x) - (1 - h) * k)
def late (h t n x w k D : ℝ) :=
  2 * (n - w) * (x - w) * (w + t) * w - 4 * w * (k - w) * (M h n x D - (k + w)) * (1 + w)
def gain (t n x w k : ℝ) := (n-w)*(x-w)*(w+t)+4*w*(k-w)*(1+w)
def total (h t n x w k D : ℝ) :=
  early h t n x w k D * gain t n x w k + late h t n x w k D * fee h n x w k

def support (t w i : ℝ) := (t-w)*(t+3*w)/4-w*i
def price (t w i : ℝ) := (w+t)*(2*w+i)/4

end
end SPR.N8.Slope
