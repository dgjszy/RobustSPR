import SPR.N9.RiseData.Discount
import SPR.N9.RiseData.Odd
import SPR.N9.RiseData.Price
import SPR.N9.RiseData.Root

/-!
# Realization of all scalar hypotheses at one physical face
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

/-- No freedom to choose independent low roots, pole prices, or odd shifts. -/
def actual (ht : lifted M) : RiseCover.State where
  p := P M / z M
  d := delta M
  x := z M / I M
  domain := range M ht
  r := R M / z M
  e := fraction M
  c := budget M
  t := slack M
  y := 1 - P M / K M
  g := gain M
  v := V M 0
  k := chi M
  rp := div_pos (R_pos M) (zp M)
  total := even_total M
  ep := fp M
  eu := (fraction_lt M ht).trans (div_lt_div_of_pos_right (eP M) (zp M))
  cp := budget_pos M
  cu := budget_cap M ht
  tp := slack_pos M
  gp := gp M
  yp := y_lower M
  yu := sub_lt_self _ (div_pos (P_pos M) (E M).kp)
  cost := cost M ht
  root := root M ht
  low := low M ht
  slack := discount M ht
  pole := pole M ht
  straight := straight M
  square := square M
  base := unit_price M
  early := early_bound M ht
  kp := (H M).scale.flip.χp.le
  ku := (H M).scale.flip.χu.le
  first := first M
  second := second M

end SPR.N9.RiseData
end
