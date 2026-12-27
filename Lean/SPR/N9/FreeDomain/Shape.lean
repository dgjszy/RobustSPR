import SPR.N9.FreeDomain.Band
import SPR.N9.FreeDomain.Stage
import SPR.N9.FreeCross.Transfer
import SPR.N9.FreeGap.Exclude

/-!
# The physical parameters of the normalized comparison
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain

abbrev z := V.n - 1
abbrev E := V.z + V.m
abbrev width := V.δ - 1
abbrev b := V.z / V.width
abbrev a := V.width / (V.l - 1)
abbrev f (T : ℝ) := bid 1 V.n V.m T 1
abbrev atN (T : ℝ) := bid 1 V.n V.m T V.n
def discountY (T : ℝ) := V.width * V.atN T / (V.n * V.Ω)
def intensity (T : ℝ) := V.z * V.z / (V.n * V.E) + (1 - V.b) * V.discountY T
def price (q : Zone) (T : ℝ) := q.load (V.f T) V.Ω V.b V.ζ
def height (q : Zone) (T : ℝ) := V.price q T + V.intensity T * (1 - V.b * V.a)

theorem width_pos : 0 < V.width := sub_pos.mpr V.δ1
theorem ep' : 0 < V.E := add_pos V.z_pos V.mp
theorem m1 : V.m < 1 := sub_lt_self _ V.vp
theorem bp : 0 < V.b := div_pos V.z_pos V.width_pos
theorem b1 : V.b < 1 := (div_lt_one V.width_pos).mpr (sub_lt_sub_right V.nδ _)
theorem ap : 0 < V.a := div_pos V.width_pos (sub_pos.mpr V.oneL)
theorem a1 : V.a < 1 := (div_lt_one (sub_pos.mpr V.oneL)).mpr
  (sub_lt_sub_right (V.δq.trans V.ql) _)
theorem bz : V.z = V.width * V.b := (mul_div_cancel₀ _ V.width_pos.ne').symm
theorem az : V.a * ((V.l - V.n) + V.z) = V.width := by
  rw [z,sub_add_sub_cancel]
  exact div_mul_cancel₀ _ (sub_pos.mpr V.oneL).ne'
theorem yGood {T : ℝ} (ht : 0 ≤ T) : 0 < V.discountY T :=
  div_pos (mul_pos V.width_pos (bid_pos one_pos (V.oneK.trans V.kn) V.mp ht V.n_pos))
    (mul_pos V.n_pos V.Ωp)

theorem intensity_pos {T : ℝ} (ht : 0 ≤ T) : 0 < V.intensity T :=
  add_pos (div_pos (mul_pos V.z_pos V.z_pos) (mul_pos V.n_pos V.ep'))
    (mul_pos (sub_pos.mpr V.b1) (V.yGood ht))

theorem lambda_pos : 0 < 1 - V.b * V.a :=
  sub_pos.mpr ((mul_lt_of_lt_one_right V.bp V.a1).trans V.b1)

theorem fee_eq (T : ℝ) :
    V.fee T * V.z * V.width = (V.n - V.v) * V.discountY T * (V.δ - V.n) := by
  have hz := V.z_pos
  have hn := V.n_pos
  have he := V.ep
  have ho := V.Op
  unfold fee high discountY atN z m
  field_simp
  ring


end SPR.N9.FreeRate.View
end
