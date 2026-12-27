import SPR.N9.FourthPair.First
import SPR.N9.FourthPair.Second
import SPR.N9.FourthPair.Interior

/-!
# The three necessary inequalities for a linear final spectral factor
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

theorem reading (A : Q.Readings) (x : ℝ) (hp : 0 < x) (hx : x < 1) :
    G.θ * (1 - x) * (1 - x * G.t) ^ 2 * (1 + x * G.δ / (G.m * G.F)) < (1 - x * G.k) ^ 2 := by
  let u := 1 - x * G.t
  let v := x * G.t / u
  have hu : 0 < u := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left hp.le hx
    (G.tj.trans G.J1).le)
  have hv : 0 < v := div_pos (mul_pos hp G.tpos) hu
  have he : v * u = x * G.t := div_mul_cancel₀ _ hu.ne'
  have hb : (1 + v) * u = 1 := by rw [add_mul,he]; unfold u; ring
  have hd : (1 - G.d * v) * u = 1 - x := by
    rw [sub_mul,mul_assoc,he]
    have h : (1 + G.d) * G.t = 1 := mul_div_cancel₀ _ (add_pos zero_lt_one G.dp).ne'
    unfold u
    linear_combination -x * h
  have hm : G.d * v < 1 := sub_pos.mp (pos_of_mul_pos_left
    (hd.trans_gt (sub_pos.mpr hx)) hu.le)
  have hk : (1 - G.x * v) * u = 1 - x * G.k := by
    rw [sub_mul,mul_assoc,he]
    unfold Geometry.k u
    ring
  have hc : (1 + v / G.c) * u = 1 + x * G.δ / (G.m * G.F) := by
    have hc := G.cp
    have hl := sub_pos.mpr G.c1
    have h₀ := G.up
    have h₁ := G.bp
    rw [add_mul,div_mul_eq_mul_div,he]
    unfold u Geometry.δ Geometry.m Geometry.F Geometry.U
    field_simp
    ring
  change G.θ * (1 - x) * u ^ 2*_ < _
  rw [← hd,← hk,← hc]
  convert mul_lt_mul_of_pos_right (Q.interior A hv hm) (pow_pos hu 4) using 1
  · ring
  · have hz := congrArg (fun t : ℝ => t ^ 2 * (1 - G.x * v) ^ 2 * u ^ 2) hb
    linarith only [hz]

/-- No endpoint may satisfy all readings at the stated physical positions. -/
theorem exclude (A : Q.Readings) (E : Early G) : False :=
  Tariff.close E ⟨Q.first A,Q.second A,Q.reading A⟩

end Tail

end
end SPR.N9.FourthPair

