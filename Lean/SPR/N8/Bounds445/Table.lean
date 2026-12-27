import SPR.N8.Bounds445.Poles
import SPR.N8.Bounds445.Conditions

/-!
# Integer rows of the terminal tables bound the actual last-root residue
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem scaleUp {u : ℕ} {x : ℝ} (h : Hi u x) (c e : ℕ) (he : 0 < e) :
    Hi (c * u / e + 1) (x * (c / (e : ℝ))) := by
  have hp : 0 < (e : ℝ) := by exact_mod_cast he
  have hh := vle.mpr (Nat.lt_mul_div_succ (c * u) he).le
  rw [vmul, vmul] at hh
  refine ⟨mul_nonneg h.nn (by positivity), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm x, mul_comm _ (e : ℝ)]
  exact (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg c)).trans hh

theorem halfLo {u : ℕ} {x : ℝ} (h : Lo u x) : Lo (u / 2) (x / 2) := by
  have hh := vle.mpr (Nat.mul_div_le u 2)
  rw [vmul, Nat.cast_ofNat] at hh
  unfold Lo
  linarith only [hh, h.le]

include h

theorem simpleRow {a c e : ℕ} (T : Terminal445.Trace P)
    (ha : (a, c, e) ∈ Cap445.Chart.simple)
    (hp : 0 < a) (he : 0 < e) (hi : unit ≤ a * b.i) :
    Hi (c * (unit - b.t) / e + 1) P.Z₁ := by
  have hh := (vone.ge.trans (vle.mpr hi)).trans (h.i.times a).le
  exact (scaleUp (h.t.comp (t1 _)) c e he).to P.Z₁_nn
    (T.simple ha (by exact_mod_cast hp) (by exact_mod_cast he) hh)

theorem simple (T : Terminal445.Trace P) : Hi b.simple P.Z₁ := by
  unfold Cell.simple
  dsimp only
  split
  · exact h.simpleRow (a := 3) T (by decide) (by decide) (by decide) (by assumption)
  split
  · exact h.simpleRow (a := 4) T (by decide) (by decide) (by decide) (by assumption)
  split
  · exact h.simpleRow (a := 10) T (by decide) (by decide) (by decide) (by assumption)
  · exact ((h.t.comp (t1 _)).times 6).to P.Z₁_nn
      (by simpa only [Nat.cast_ofNat, mul_comm] using T.fallback)

theorem dgHigh {a : ℕ} (ha : 6 ≤ a) (he : a * unit ≤ 10 * b.dg) :
    (a : ℝ) ≤ 10 * (2 * P.G.i - 3 * P.G.w) := by
  have hp : 0 < b.dg := by
    have hh : 0 < a * unit := Nat.mul_pos (by omega) (by decide)
    omega
  have hl : 3 * b.w ≤ 2 * b.i := (Nat.sub_pos_iff_lt.mp hp).le
  have hh := vle.mpr he
  rw [vmul, vmul, vone, mul_one, Cell.dg, vsub hl, vmul, vmul] at hh
  push_cast at hh
  linarith only [hh, h.i.le, h.w.le]

theorem refinedRow (T : Terminal445.Trace P) {a c : ℕ}
    (ha : (a, c, 100) ∈ Cap445.Chart.refined) (hp : 6 ≤ a) (hi : a * unit ≤ 10 * b.dg) :
    Hi (c * high (unit - b.t / 2) b.M / 100 + 1) P.Z₁ := by
  have ht := (halfLo h.t).comp (by linarith only [t1 P.G])
  have he := T.refined ha (by exact_mod_cast hp) (by norm_num) (h.dgHigh hp hi)
  rw [mul_comm P.M] at he
  exact (scaleUp (ht.mul h.M) c 100 (by decide)).to P.Z₁_nn he

theorem table (T : Terminal445.Trace P) : Hi b.table P.Z₁ := by
  unfold Cell.table
  dsimp only
  split
  · apply (h.simple T).best
    unfold Cell.index
    split
    · exact h.refinedRow (a := 19) T (by decide) (by decide) (by assumption)
    split
    · exact h.refinedRow (a := 18) T (by decide) (by decide) (by assumption)
    split
    · exact h.refinedRow (a := 16) T (by decide) (by decide) (by assumption)
    split
    · exact h.refinedRow (a := 14) T (by decide) (by decide) (by assumption)
    split
    · exact h.refinedRow (a := 12) T (by decide) (by decide) (by assumption)
    split
    · exact h.refinedRow (a := 10) T (by decide) (by decide) (by assumption)
    split
    · exact h.refinedRow (a := 8) T (by decide) (by decide) (by assumption)
    · exact h.refinedRow (a := 6) T (by decide) (by decide) (by assumption)
  · exact h.simple T

end Fits

end
end SPR.N8.Bounds445
