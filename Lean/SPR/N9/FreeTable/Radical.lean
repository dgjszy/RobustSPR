import SPR.N9.FreeTable.Value

/-!
# Strip the same positive factor from the three cleared coefficients
-/

noncomputable section
namespace SPR.N9.FreeTable
open SPR.N8 Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open Panels (vec)

def triple (w p q : ℝ) : Row ℝ := ⟨w + p + q,p,q⟩

theorem radical {w p q : ℝ} : Sound (triple w p q) ↔ w ≤ 2 * Real.sqrt (p * q) := by
  rw [Sound,triple]
  dsimp only
  rw [show w + p + q - p - q = w by ring]

theorem common_scale {t w p q : ℝ} (ht : 0 < t)
    (h : Sound (triple (t * w) (t * p) (t * q))) : Sound (triple w p q) := by
  rw [radical,mul_mul_mul_comm t p t q,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ht.le] at h
  rw [radical]
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) ht

/-- The common expression evaluated at physical x, y, κ and a chosen numerator r. -/
def test (C b m a z n E y H r μ κ R V : ℝ) :=
  let L := 1 - b * a
  let N := H - μ * r
  let T := H - z * κ * r
  let K := (1 - b) * H + b * r
  let B := b + z * κ * (1 - b)
  let I := C * κ + a * (1 - z * κ)
  let W := n * (C + m * a) * N * (T * R - B * V)-
    R * (C * L * H * T + n * E * y * r * ((L + (1 - b) * I) * H + b * a * r))
  let P := n * (C + m * a) * N * I * K * R
  let Q := n * E * y * K * V
  triple W P Q

/-- The integer formula after the bids have been cleared, prior to cancellation. -/
def packed (C b m a z n E y H r μ k R V B O G J : ℝ) :=
  let L := 1 - b * a
  let M := G * n * E
  let A := B * O * r
  let W := B * O * M * H
  let D := O * W - μ * O * M * A
  let T := J * W - z * k * A * M
  let K := (1 - b) * W + b * A * M
  let Z := b * J + z * k * (1 - b)
  let Q := B * O * V
  let I := C * k + a * (J - z * k)
  let Y := G * O * y
  triple (n * (C + m * a) * D * (T * R - Z * Q * M)-
    R * (C * O * L * W * T + n * n * E * E * Y * A * ((L * J + (1 - b) * I) * W + b * a * J * A * M)))
    (n * (C + m * a) * D * I * K * R) (n * n * J * E * E * Y * K * Q)

set_option maxHeartbeats 2400000 in
theorem unpack {C b m a z n E y H r μ κ R V B O G J : ℝ}
    (hn : 0 < n) (he : 0 < E) (hb : 0 < B) (ho : 0 < O)
    (hg : 0 < G) (hj : 0 < J)
    (h : Sound (packed C b m a z n E y H r μ (J * κ) R V B O G J)) :
    Sound (test C b m a z n E y H r μ κ R V) := by
  let t := O * J * (B * O * (G * n * E))^2
  have ht : 0 < t := by unfold t; positivity
  unfold test
  dsimp only
  apply common_scale ht
  convert h using 1
  unfold packed triple t
  congr 1 <;> ring


end SPR.N9.FreeTable
end
