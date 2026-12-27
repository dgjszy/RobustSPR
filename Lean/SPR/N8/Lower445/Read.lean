import SPR.N8.Projection445.Harmonic

/-!
# Obtaining the lower quadratic and both readings from the 56 ending
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


/-- The last positions use cells five and six, in that order. -/
def test (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  let i := Early.position k
  decide (Bridge112.Pattern k c.1 c.2 false (i 0) (i 1) (i 2) (i 3)
    (i 4) (i 5) (i 6) (i 7) (i 8))

theorem selected : test .positive (4, 8) = true := by decide +kernel

/-- Both the late comparison and the early price use this very quadratic. -/
structure Reading extends Basis where
  data : toBasis.Source
  small : L.p * (P.h + P.j) ≤ 2 * L.m * P.h * P.j

namespace Reading

variable (B : Reading)

theorem mean_pos : 0 < B.L.m := by
  have hh := B.sp.trans B.sh
  have hj := B.sp.trans B.sj
  have h := lt_of_lt_of_le (mul_pos B.L.pp (add_pos hh hj)) B.small
  exact pos_of_mul_pos_right (pos_of_mul_pos_left
    (pos_of_mul_pos_left h hj.le) hh.le) (by norm_num)

theorem disc : B.Q.e ^ 2 ≤ B.Q.C := by
  have hp := B.pos
  change (B.R * (B.L.m - B.P.s) / B.L.val B.P.s) ^ 2 ≤ B.R ^ 2 / B.L.val B.P.s
  field_simp
  have h : (B.L.m - B.P.s) ^ 2 ≤ B.L.val B.P.s := by
    linarith only [B.L.lower B.mean_pos.le B.P.s]
  gcongr

def profile : Projection445.Profile :=
  ⟨B.G, B.Q, B.readings B.data, B.early, B.disc⟩

end Reading

variable {K : Box 8} {W : Witness K}
  {t a b w v x y m p : Fin W.chart.rows}
  (R : W.Regular) (H : Bridge112.Pattern W.chart W.left W.right false t a b w v x y m p)
  (N : Lower44.Normal W false (Lower44.place R H.2))

def read : Reading :=
  ⟨basis R H N (at_second R H N), source R H N (at_second R H N),
    Shared44.small R H N⟩

/-- Existence uses the actual nine readings without moving the first node. -/
theorem obtainReading (he : test W.chart W.cuts = true) : Nonempty Reading := by
  have hh := of_decide_eq_true he
  have hr : W.Regular := ⟨hh.1.1, hh.1.2.1⟩
  obtain ⟨L⟩ := Lower44.normal hr hh.2
  exact ⟨read hr hh L⟩

end
end SPR.N8.Lower445
