import SPR.N8.Lower445.Select
import SPR.N8.Lower445.First

/-!
# The first weak root costs twice the lower quartic at every later negative reading
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


open Polynomial View Bridge112

/-- These inequalities concern the ordinary (unshifted) physical roots.
The comparison is nonstrict only at the first weak even zero. -/
structure Origin (B : Reading) (c : ℝ) : Prop where
  small : c * B.P.τ < B.P.r
  atWeak : 2 * B.P.low B.P.r ≤ B.data.E B.P.r
  gap : ∀ t, B.data.E t = B.F t + B.P.low t

variable {K : Box 8} {W : Witness K}
  {t a b w v x y m p : Fin W.chart.rows}
  (R : W.Regular) (H : Bridge112.Pattern W.chart W.left W.right false t a b w v x y m p)
  (N : Lower44.Normal W false (Lower44.place R H.2))

theorem even_price (u : ℝ) :
    let B := read R H N
    B.data.E u = B.F u + B.P.low u := by
  let B := read R H N
  have h₁ : N.δ * (E K false true).eval u = B.F u := by
    rw [Lower44.value W, ← mul_assoc, lead R H N, one_mul]
    change Lower44.quartic B.P.ρ B.P.f B.P.γ B.P.δ u = _
    unfold Lower44.quartic Basis.F
    ring
  have h₂ : N.δ * (-(E K false false).eval u) = B.P.low u := by
    rw [raw_low R H N, ← mul_assoc, ← direct_top W, lead R H N, one_mul]
    rfl
  change N.δ * (View.ev false (evenWidth K)).eval u = _
  rw [← even_gap, eval_sub]
  change _ = B.F u + B.P.low u
  linarith only [h₁, h₂]

theorem double_price
    (he : 0 ≤ (evenEnd K true).eval (R.root false 0) +
      (evenEnd K false).eval (R.root false 0)) :
    let B := read R H N
    2 * B.P.low B.P.r ≤ B.data.E B.P.r := by
  let B := read R H N
  have h₂ : N.δ * (-(E K false false).eval B.P.r) = B.P.low B.P.r := by
    rw [raw_low R H N, ← mul_assoc, ← direct_top W, lead R H N, one_mul]
    rfl
  change 0 ≤ (E K false true).eval B.P.r + (E K false false).eval B.P.r at he
  change 2 * B.P.low B.P.r ≤ N.δ * (View.ev false (evenWidth K)).eval B.P.r
  rw [← even_gap, eval_sub]
  linarith only [h₂, mul_nonneg N.dp.le he]

theorem obtainOrigin (u : Shift.Run K) (hc : u.cuts = (4, 8)) {c : ℝ} (hp : 0 < c) :
    ∃ B : Reading, Origin B c := by
  obtain ⟨i, hR, hs⟩ := select u hc hp
  have tt : test (u.s i).witness.chart (u.s i).witness.cuts = true := by
    rw [u.chart i, u.repeated i, hc]
    exact selected
  have hh := of_decide_eq_true tt
  obtain ⟨L⟩ := Lower44.normal hR hh.2
  exact ⟨read hR hh L, hs.small, double_price hR hh L hs.compare, even_price hR hh L⟩

end
end SPR.N8.Lower445
