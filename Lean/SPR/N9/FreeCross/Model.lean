import SPR.N9.FreeRows.Price
import SPR.N8.Intersection.Normalize

/-!
# Data for applying the two-residue intersection theorem
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open SPR.N8.Intersection

def fee (T : ℝ) := (V.δ - V.n) * (V.high T / V.n) / V.Ω
def floor (T : ℝ) := 1 + V.m * bid 1 V.n V.m T 1 * (V.Ω - 1) / ((V.n - 1) * V.Ω)

theorem fee_pos {T : ℝ} (hT : 0 ≤ T) : 0 < V.fee T := by
  have h₀ := V.oneK.trans V.kn
  have hf := bid_pos one_pos h₀ V.mp hT V.n_pos
  have h := mul_pos hf (div_pos (add_pos V.z_pos V.mp) V.z_pos)
  exact div_pos (mul_pos (sub_pos.mpr V.nδ) (div_pos h V.n_pos)) V.Ωp

theorem ceiling_lt : V.ceiling < 1 :=
  sub_lt_self _ (div_pos (mul_pos V.mp V.ζp) (sub_pos.mpr V.vδ))

theorem ceiling_pos : 0 < V.ceiling := by
  have he : V.ζ < 1 := (div_lt_one V.Ωp).mpr (sub_lt_self _ (V.Np.trans V.Nδ))
  apply sub_pos.mpr
  rw [div_lt_iff₀ (sub_pos.mpr V.vδ),one_mul]
  exact (mul_lt_of_lt_one_right V.mp he).trans (sub_lt_sub_right V.δ1 _)

theorem inv_pos : 0 < 1 / V.n := div_pos one_pos V.n_pos

theorem inv_small : 1 / V.n < 1 := (div_lt_one V.n_pos).mpr (V.oneK.trans V.kn)

theorem inv_bound : 1 / V.n < V.Y / V.γ :=
  (div_lt_div_of_pos_right V.nY V.n_pos).trans
    (div_lt_div_of_pos_left V.Yp V.γp V.γn)

/-- Allow any simultaneous lower price at 1 consistent with the ceiling at v. -/
structure Choice where
  T : ℝ
  X : ℝ
  tp : 0 ≤ T
  cap : T ≤ max V.τ V.m
  price : V.ceiling * (1 + V.m * X) ≤ V.floor T
  sign : 1 < X * (V.l - 1)

variable {V : View}

def Choice.model (H : V.Choice) : Model where
  E := V.n - V.v
  Z := V.n - 1
  U := V.n + V.τ
  L := V.l - V.n
  D := V.δ - V.n
  P := V.p - V.n
  Q := V.q - V.n
  V := 1
  W := 1 / V.n
  C := V.fee H.T
  X := H.X
  zp := V.z_pos
  ze := sub_lt_sub_left V.v1 _
  zu := (sub_le_self _ zero_le_one).trans (le_add_of_nonneg_right V.τp.le)
  pp := sub_pos.mpr V.np'
  pd := sub_lt_sub_right V.pδ _
  dq := sub_lt_sub_right V.δq _
  ql := sub_lt_sub_right V.ql _
  wp := V.inv_pos
  wv := V.inv_small
  cp := V.fee_pos H.tp
  sign := by rw [add_comm (V.n - 1),sub_add_sub_cancel]; exact H.sign


end SPR.N9.FreeRate.View
end
