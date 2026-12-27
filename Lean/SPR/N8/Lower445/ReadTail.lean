import SPR.N8.Lower445.Last
import SPR.N8.Terminal445.Trace

/-!
# One actual upper odd end above and below zero
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


open Terminal445

/-- Only position and sign data are needed after the derivative test. -/
structure End (B : Reading) where
  p : ℝ
  δp : B.P.δ < p
  nδ : B.P.N < B.P.δ
  pl : p < B.P.l
  yg : B.P.z < B.P.γ
  slope : 2 * (1 / (p - B.P.z)) + 2 * (1 / (p - B.P.x)) -
      1 / (p - B.P.d) - 1 / (p - B.P.c) < 1 / (p - B.P.j)
  negative : B.P.H p + B.P.D p < 0
  across : ∀ t, B.P.d ≤ t → t ≤ B.P.β → 0 < B.P.H t + B.P.D t

open Polynomial View

variable {K : Box 8} {W : Witness K}
  {t a b w v x y m p : Fin W.chart.rows}
  (R : W.Regular) (H : Bridge112.Pattern W.chart W.left W.right false t a b w v x y m p)
  (N : Lower44.Normal W false (Lower44.place R H.2))

theorem read_upper (t : ℝ) :
    (read R H N).P.H t + (read R H N).P.D t = N.γ * (View.H K false true).eval t := by
  change (Bridge112.pos R H N).H t + N.γ * (D K false).eval t = _
  rw [Bridge112.read_h, ← eval_gap]
  ring

/-- No order of the last true lower odd root and the weak odd root is required. -/
def finish : End (read R H N) := by
  let C := contact R H N
  refine ⟨C.p, before_last R H N,
    W.band_lt false (show rootIndex 5 false < rootIndex 6 true by decide), C.pl, ?_, C.main, ?_, ?_⟩
  · have h₁ := W.band_cmp false m 4
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cm, _, _, _, _, _, _, _, sm, _⟩ := H.2
    rw [cm, sm] at h₁
    have h₂ : C.m < W.band false 4 true := h₁.2.mpr (by decide)
    exact C.yh.trans (C.hm.trans h₂)
  · rw [read_upper]
    exact mul_neg_of_pos_of_neg N.gp (negative R H N)
  · intro z hd hx
    rw [read_upper]
    exact mul_pos N.gp (interval R H N z hd hx)

end
end SPR.N8.Lower445
