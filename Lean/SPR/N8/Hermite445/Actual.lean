import SPR.N8.Hermite445.Residues
import SPR.N8.Window445.Discount
import SPR.N8.Lower445.Transfer

/-!
# Simultaneous physical readings on the selected translate
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial

open Filter Topology Scale44 Shared44 Lower445

namespace Physical

variable (B : Reading)

open General General.RadiusBound View Bridge112

variable {K : Box 8} {W : Witness K}
  {t a b w v x y m p : Fin W.chart.rows}
  (R : W.Regular) (H : Bridge112.Pattern W.chart W.left W.right false t a b w v x y m p)
  (N : Lower44.Normal W false (Lower44.place R H.2))

theorem actual : Valid (read R H N) := by
  let C := read R H N
  constructor
  · intro z hz
    have hn := W.spectrum_nonneg false true false z hz
    rw [Bridge112.first R H N] at hn
    exact nonneg_of_mul_nonneg_right hn N.sp
  · exact ⟨(Jet.constant N.dp.le).mul
      (Jet.width C.P.ap C.P.ab (W.even_width false))⟩

/-- We select only once. In particular neither window inequalities nor
terminal derivatives require passing to independent subsequences. -/
theorem obtain_all (u : Shift.Run K) (hc : u.cuts = (4, 8)) :
    ∃ C : Reading, Origin C Window445.count ∧ Valid C ∧ Nonempty (End C) := by
  obtain ⟨i, hR, hs⟩ := select u hc (show 0 < Window445.count by norm_num [Window445.count])
  have tt : Lower445.test (u.s i).witness.chart (u.s i).witness.cuts = true := by
    rw [u.chart i, u.repeated i, hc]
    exact Lower445.selected
  have hh := of_decide_eq_true tt
  obtain ⟨L⟩ := Lower44.normal hR hh.2
  exact ⟨read hR hh L, ⟨hs.small, double_price hR hh L hs.compare, even_price hR hh L⟩,
    actual hR hh L, ⟨finish hR hh L⟩⟩

end Physical

end
end SPR.N8.Hermite445
