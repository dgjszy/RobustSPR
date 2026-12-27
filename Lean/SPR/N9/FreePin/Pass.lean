import SPR.N9.FreePin.Blend

/-!
# Weak signs suffice at all old test points
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

/-- A negative test may also move, but it must remain strictly beyond s. -/
structure Tests (W : ℝ[X]) : Prop where
  bound : W.natDegree ≤ 8
  start : 0 ≤ C.bid W 0
  second : C.bid W C.ω ≤ 0
  third : C.bid W C.α ≤ 0
  first : 0 ≤ C.bid W C.z
  low : C.bid W C.a ≤ 0
  next : 0 ≤ C.bid W C.η
  before : C.bid W C.π ≤ 0
  after : 0 ≤ C.bid W C.K
  down : C.bid W C.v ≤ 0
  up : 0 ≤ C.bid W C.x
  firstY : C.bid W C.Y ≤ 0
  nextY : 0 ≤ C.bid W C.γ
  late : C.bid W C.y ≤ 0
  under : C.bid W C.N ≤ 0
  above : C.bid W C.δ ≤ 0

theorem raise {W : ℝ[X]} {e t : ℝ} (he : 0 < e) (hl : e < 1)
    (hs : Signed true (C.base.eval t)) (h : 0 ≤ C.bid W t) :
    Signed true ((C.blend W e).eval t) := by
  rw [C.read]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.le) h) (mul_pos he hs)

theorem lower {W : ℝ[X]} {e t : ℝ} (he : 0 < e) (hl : e < 1)
    (hs : Signed false (C.base.eval t)) (h : C.bid W t ≤ 0) :
    Signed false ((C.blend W e).eval t) := by
  rw [C.read]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) h)
    (mul_neg_of_pos_of_neg he hs)

theorem positive {W : ℝ[X]} {t : ℝ} (h : 0 < C.bid W t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < (C.blend W e).eval t := by
  simp only [C.read]
  have ho : IsOpen {e : ℝ | 0 < (1-e)*C.bid W t + e*C.base.eval t} :=
    isOpen_lt continuous_const (by fun_prop)
  exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (by simpa using h))

theorem negative {W : ℝ[X]} {t : ℝ} (h : C.bid W t < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (C.blend W e).eval t < 0 := by
  simp only [C.read]
  have ho : IsOpen {e : ℝ | (1-e)*C.bid W t + e*C.base.eval t < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (by simpa using h))

end
end SPR.N9.FreePin.Layout
