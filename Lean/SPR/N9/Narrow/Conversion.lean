import SPR.N9.Narrow.Specialize
import SPR.N9.Narrow.Clear

/-!
# Identification of the polynomial with the price paid by the actual box
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


def basicCash (k j : ℕ) (X : ℝ) :=
  S.f₀ + S.ce₀ + k * (S.V * (1 - S.δ * S.q₀)) + j * S.parabola X

theorem basic_cash (s k j : ℕ) (X : ℝ) :
    S.basicCash k j X + S.due s = S.cash s k j X := by
  rw [basicCash,cash]
  ring

theorem clear_rate (k j : ℕ) (X : ℝ) :
    Price.rate (j : ℝ) k S.B S.pad (S.modulus * S.V - S.z * (2 * (S.p - S.n)))
      (S.V * (S.modulus - S.δ * (2 * (S.p - S.n)))) S.z X S.V S.modulus S.δ
      (2 * (S.p - S.n)) S.e S.scale = S.B * S.pad * S.modulus * S.basicCash k j X := by
  exact Price.rate_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.clear_ce S.clear_f S.clear_q

theorem clear_slope (s k j : ℕ) (X : ℝ) :
    Price.slope (s : ℝ) j k S.B S.z S.scale S.V X S.e (S.u₀ s) S.p S.δ =
      S.δ * S.z * S.scale * S.u₀ s * (1 + S.B * S.slope s k j X) :=
  Price.slope_eq _ _ _ _ _ _ _ _ _ _ _ _ S.δp S.zp S.scale_pos (S.u₀p s) rfl

theorem clear_price (s k j g : ℕ) (X : ℝ) :
    S.certPrice s k j g X =
      6 * S.B * S.modulus * S.pad * S.u₀ s ^ 2 * S.scale * S.assess (S.floorPrice s k j g X) := by
  let D := 2 * (S.p - S.n)
  let L := S.modulus
  let F := L * S.V - S.z * D
  let u := S.u₀ s
  let T := Price.rate (j : ℝ) k S.B S.pad F (S.V * (L - S.δ * D)) S.z X S.V L S.δ D S.e S.scale
  let w := Price.slope (s : ℝ) j k S.B S.z S.scale S.V X S.e u S.p S.δ
  simp only [certPrice,Price.calcPrice,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat]
  change 6 * T * u ^ 2 * S.scale +
    3 * S.B * (L * (2 * S.p - (1 + S.B) * S.V) * (1 + S.p) + 2 * S.p * S.δ * F) *
      S.pad * u * S.scale * s -
    2 * S.B * L * S.pad * u * S.scale * s * S.A₀ * (1 + S.B) * (1 + S.p) -
    2 * L * S.A₀ * (3 - 2 * S.ratio) *
      (S.pad * u ^ 2 * S.scale - S.δ * S.z ^ g * (S.z + S.B * j * (S.V - X)) * w) = _
  have hm := Price.deduction (B := S.B) (a := S.scale) (w := S.slope s k j X)
    (M := S.mass s j g X) (Z := S.slack j X) (u := u) (z := S.z) (d := S.δ)
    (E := S.pad) (g := g) (S.clear_mass s j g X)
  dsimp only [T,w,F,L,D,u]
  rw [S.clear_rate k j X,S.clear_slope s k j X,S.clear_f,
    mul_assoc S.B (j : ℝ) (S.V - X)]
  unfold slack at hm
  rw [hm]
  rw [Price.final_sum (B := S.B) (p := S.p) (r := S.ratio) (s := (s : ℝ))
    (d := S.δ) (L := S.modulus) (V := S.V) (a := S.scale) (f := S.f₀)
    (E := S.pad) (u := S.u₀ s) (A := S.A₀) (fee := S.basicCash k j X)
    (due := S.due s) (tax := S.tax)
    (R := 1 - (1 + S.B * S.slope s k j X) * S.mass s j g X) S.Bp (S.clear_due s) S.clear_tax]
  rw [S.basic_cash]
  rfl

end Site

end
end SPR.N9.Billing

