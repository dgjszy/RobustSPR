import SPR.N9.Span45.Harmonic

/-!
# Clear all physical units from the optimal test
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

private theorem convert_scale {x h k p d fee : ℝ}
    (hx : 0 < x) (hh : 0 < h) (hk : 0 < k) (hp : 0 < p) (hd : 0 < d)
    (H : (h - k)^2 * (fee * p * (d + x) * x * d) <
      4 * (h - d) * (k - d) * (h * (p + x) * (k + x) * ((d + x) + d))) :
    x/d*(1+x/d)*(x/k-x/h)^2*fee <
      4*(2+x/d)*(x/d-x/h)*(x/d-x/k)*(1+x/p)*(1+x/k) := by
  field_simp
  linarith only [H]

theorem normalized (h : L.k < L.h) :
    L.right L.d*(1+L.right L.d)*(L.right L.k-L.right L.h)^2*L.fee <
    4*(2+L.right L.d)*(L.right L.d-L.right L.h)*(L.right L.d-L.right L.k)*
    (1+L.right L.p)*(1+L.right L.k) := by
  apply convert_scale L.dl (sub_pos.mpr L.vh) (sub_pos.mpr L.vk)
    (sub_pos.mpr L.vp) (sub_pos.mpr L.vd)
  have hi := L.harmonic h
  unfold len at hi ⊢
  linarith only [hi]

end
end SPR.N9.Across45.Layout
