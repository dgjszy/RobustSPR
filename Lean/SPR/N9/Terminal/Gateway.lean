import SPR.N9.Terminal.Levels
import SPR.N9.Terminal.Contact

/-!
# Four early sign changes in either of two orders
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands

/-- The two inner contacts may lie on either side of the first gap.
Only three lower prices will occur again in the terminal comparison. -/
structure Gateway (f : ℝ[X]) (s : Bool) (α r ρ ξ : ℝ) where
  z₀ : ℝ
  z : ℝ
  a : ℝ
  e₀ : ℝ
  e : ℝ
  az : α < z₀
  zs : z₀ ≤ z
  za : z < a
  ae : a < e₀
  es : e₀ ≤ e
  ex : e < ξ
  ra : r < a
  re : ρ < e
  first : Signed s (f.eval z₀)
  next : Signed s (f.eval z)
  middle : Signed (!s) (f.eval a)
  before : Signed s (f.eval e₀)
  last : Signed s (f.eval e)

namespace Gateway

variable {f : ℝ[X]} {s : Bool} {α r ρ ξ : ℝ}
variable (G : Gateway f s α r ρ ξ)
theorem left : α < G.z := G.az.trans_le G.zs
theorem right : G.a < G.e := G.ae.trans_le G.es

end Gateway

end
end SPR.N9.Terminal
