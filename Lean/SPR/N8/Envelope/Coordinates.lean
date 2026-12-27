import SPR.N8.Envelope.Scene
import SPR.N8.Reverse567.Crossing

/-!
# Translate the physical pivot and divide by the distance to x
-/

namespace SPR.N8.Envelope

noncomputable section

open Reverse567

/-- Use the same scale for every distance, including the physical origin.
The gains and the surplus are dimensionless. -/
def read (B : Frame) (w : ℝ) : Scene :=
  let t := B.x - w
  { z := (B.n - B.x) / t
    D := (B.δ - B.n) / t
    m := (B.x - B.v) / t
    H := (B.x - B.i) / t
    k := (B.k - w) / t
    Y := (B.Y - w) / t
    γ := (B.γ - w) / t
    τ := w / t
    a := (w - B.α) / t
    B := B.gapE / t
    T := B.firstLoss / t ^ 2
    Ω := ((B.O - w) / B.f - (B.δ - w)) / t
    ε := B.χ w B.x - 1
    r := (B.ξ - B.η) / t
    ratio := B.ratioH w
    bx := B.oddRatio w B.x
    bn := B.oddRatio w B.n }

namespace Axis

variable {B : Frame} {w : ℝ} (P : B.Pivot w)

include P

theorem scale : 0 < B.x - w := sub_pos.mpr (P.wi.trans B.ix)
theorem wx : w < B.x := P.wi.trans B.ix
theorem wn : w < B.n := P.wi.trans B.i_n
theorem wk : w < B.k := P.wi.trans B.ik
theorem wv : w < B.v := P.bounds.2.trans_lt B.uv
theorem wd : w < B.δ := P.wi.trans B.iδ

theorem n : (read B w).n = (B.n - w) / (B.x - w) := by
  have ht := scale P
  dsimp only [Scene.n, read]
  field_simp
  ring

theorem i : (read B w).i = (B.i - w) / (B.x - w) := by
  have ht := scale P
  dsimp only [Scene.i, read]
  field_simp
  ring

theorem δ : (read B w).δ = (B.δ - w) / (B.x - w) := by
  rw [Scene.δ, n P]
  dsimp only [read]
  rw [← add_div]
  congr 1
  ring

omit P in
theorem c : (read B w).c = (B.δ - B.x) / (B.x - w) := by
  dsimp only [Scene.c, read]
  rw [← add_div]
  congr 1
  ring

theorem U : (read B w).U = B.n / (B.x - w) := by
  rw [Scene.U, n P]
  dsimp only [read]
  rw [← add_div, sub_add_cancel]

omit P in
theorem J : (read B w).J = B.excess / (B.x - w) := by
  dsimp only [Scene.J, read, Frame.excess]
  rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right]

theorem debt : (read B w).debt = B.debt / (B.x - w) ^ 2 := by
  rw [Scene.debt, i P]
  dsimp only [read, Frame.debt]
  rw [← sub_div, sub_sub_sub_cancel_right, div_mul_div_comm, ← sq, sub_div]

theorem excess :
    (read B w).Ω - (read B w).J = B.reserve w / (B.f * (B.x - w)) := by
  have ht := scale P
  have hf := B.fp
  rw [J (B := B) (w := w)]
  dsimp only [read, Frame.reserve]
  field_simp
  ring

theorem sum :
    (read B w).δ + (read B w).Ω = (B.O - w) / (B.f * (B.x - w)) := by
  rw [δ P]
  dsimp only [read]
  rw [← add_div, add_sub_cancel]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem ratioE : (read B w).Tstar = B.ratioE w := by
  have ht := scale P
  have hf := B.fp
  rw [Scene.Tstar, sum P, δ P, Frame.ratioE]
  field_simp

theorem K :
    (1 + (read B w).K) * (B.x - w) = (B.x ^ 2 + B.x * w + w ^ 2) / (2 * w + B.x) := by
  have ht := scale P
  have hw := P.pw
  have hx := B.xp
  dsimp only [Scene.K, read]
  field_simp
  ring

end Axis

end
end SPR.N8.Envelope
