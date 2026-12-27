import SPR.N9.FreePin.Threshold

/-!
# Explicit lower and upper prices without a free gain
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def lowerEven (t : ℝ) :=
  -((C.F false).eval t * (C.F true).eval t * C.W false t) /
    (C.price.eval t*C.W true t)

def lowerOdd (t : ℝ) :=
  -((C.H false).eval t * (C.H true).eval t * C.W true t) /
    (C.price.eval t*C.W false t)

def lowerPrice := max 0 (max (C.lowerEven C.u) (C.lowerOdd C.y))

def pinned := (C.F true).eval C.s * (C.H true).eval C.s / C.price.eval C.s

theorem Wpos (e : Bool) {t : ℝ} (ht : 0 < t) : 0 < C.W e t :=
  C.ok.pos _ _ (add_pos ht C.pos)

theorem price_v : C.price.eval C.v < 0 := by
  have hK := C.Kv
  have hx := C.vd.trans C.dx
  have hY := hx.trans (C.xk.trans C.kY)
  have hπ := C.πK.trans hK
  have hα := C.αz.trans (C.za.trans (C.aη.trans (C.ηπ.trans hπ)))
  have hω := C.ωα.trans hα
  rw [C.price_eval]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos (mul_pos (C.origin.trans hω) (sub_pos.mpr hω))
      (sub_pos.mpr hα)) (sub_pos.mpr hπ)) (sub_pos.mpr hK))
    (sub_neg.mpr hx)) (sub_neg.mpr hY)) (sub_neg.mpr (hY.trans C.Yγ))

theorem fees {g : ℝ} (hs : C.π < C.s) :
    (0 ≤ g ∧ C.evenTest C.u g ∧ C.oddTest C.y g ∧ C.oddTest C.a g ∧ C.evenTest C.v g) ↔
    C.lowerPrice ≤ g ∧ g ≤ min (C.lowerOdd C.a) (C.lowerEven C.v) := by
  have ha := C.zpos.trans C.za
  have hu := C.s_pos.trans C.su
  have hv := hu.trans (C.ui.trans (C.iK.trans C.Kv))
  have hy := hv.trans (C.vd.trans (C.dx.trans (C.xk.trans
    (C.kY.trans (C.Yγ.trans (C.γn.trans C.ny))))))
  have ha' := C.price_low (C.αz.trans C.za) (C.aη.trans C.ηπ)
  have hu' := C.price_mid (hs.trans C.su) (C.ui.trans C.iK)
  have hy' := C.price_high (C.γn.trans C.ny)
  simp only [lowerPrice,lowerOdd,lowerEven,max_le_iff,le_min_iff,
    div_le_iff₀ (mul_pos hu' (C.Wpos true hu)),div_le_iff₀ (mul_pos hy' (C.Wpos false hy)),
    le_div_iff_of_neg (mul_neg_of_neg_of_pos ha' (C.Wpos false ha)),
    le_div_iff_of_neg (mul_neg_of_neg_of_pos C.price_v (C.Wpos true hv)),
    evenTest,oddTest,mul_assoc]
  tauto

theorem obstruction (hs : C.π < C.s) :
    min C.pinned (min (C.lowerOdd C.a) (C.lowerEven C.v)) ≤ C.lowerPrice := by
  by_cases h : C.lowerPrice ≤ min (C.lowerOdd C.a) (C.lowerEven C.v)
  · obtain ⟨hg,hu,hy,ha,hv⟩ := (C.fees hs).mpr ⟨le_rfl,h⟩
    exact min_le_of_left_le ((div_le_iff₀ (C.price_mid hs C.sK)).mpr
      (C.threshold hg ha hv hy hu hs))
  exact min_le_of_right_le (le_of_not_ge h)

end
end SPR.N9.FreePin.Layout
