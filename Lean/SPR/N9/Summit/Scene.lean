import SPR.N9.Crest.Clamp
import SPR.N9.Crest.Exclude
import SPR.N9.Twin.Field

/-!
# One genuine panel and its provisional displaced distance
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin

/-- σ in the panel is the actual value S. The moved value w may be at or below one. -/
structure Scene where
  P : Panel
  w : ℝ
  ws : w ≤ P.σ
  rise : 0 < phi P
  inv : 1 / P.X - 1 / P.E < 1 / P.B - 1
  odd : Quartic P
  second : (P.b - w) * (P.b - P.X) * (P.b + P.β) * (P.b - P.H) ^ 2 <
    (P.b + P.δ) * (P.b - P.C) * (P.b - P.D) * P.b * (P.b - P.B)
  third : (P.U - w) * (P.U + P.β) * (P.U - P.H) ^ 2 * (P.E - P.U) * P.Q <
    (P.U + P.δ) * (P.C - P.U) * (P.U - P.D) * P.U * (P.U - 1)
  fourth : (w - P.V) * P.charge * P.Q * (1 + P.β) * (1 - P.H) * (1 - P.B) <
    (P.C - P.V) * (P.X - P.V) * (1 + P.δ) * (1 - P.D)

namespace Scene
variable (U : Scene)
def z := max 0 (U.w - 1)
def μ := 1 / (1 + U.P.δ)
def k := (1 + U.P.δ) / (1 + U.P.β)

theorem nonneg : 0 ≤ U.z := le_max_left _ _
theorem wz : U.w - 1 ≤ U.z := le_max_right _ _
theorem bound : U.z ≤ U.P.σ - 1 :=
  max_le (sub_pos.mpr U.P.s1).le (sub_le_sub_right U.ws _)

theorem hb : U.P.H < U.P.B := U.P.hg.trans U.P.gb
theorem bd : U.P.B < U.P.D := U.P.bf.trans U.P.fd
theorem gf : U.P.G < U.P.F := U.P.gb.trans U.P.bf
theorem δp : 0 < 1 + U.P.δ := add_pos one_pos U.P.dp
theorem βp : 0 < 1 + U.P.β := add_pos one_pos (U.P.dp.trans U.P.db)
theorem kp : 0 < U.k := div_pos U.δp U.βp
theorem k1 : U.k < 1 := (div_lt_one U.βp).mpr (add_lt_add_right U.P.db _)
theorem mp : 0 < U.μ := one_div_pos.mpr U.δp
theorem m1 : U.μ < 1 := (div_lt_one U.δp).mpr (lt_add_of_pos_right _ U.P.dp)
theorem sc : U.P.σ < U.P.C := U.P.sx.trans (U.P.xu.trans U.P.uc)
theorem xb : U.P.X < U.P.b := U.P.xu.trans (U.P.uc.trans U.P.cb)
theorem cp : 0 < U.P.C - 1 := sub_pos.mpr U.P.c1

def slope (x : ℝ) := (x + U.P.δ) / (x + U.P.β) * ((U.P.D - x) / (1 - x)) *
    ((U.P.C - x) / (U.P.σ - x))
end Scene

end
end SPR.N9.Summit
