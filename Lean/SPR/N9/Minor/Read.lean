import SPR.N9.Minor.Formula

/-!
# The homogeneous jet is the jet of the rational monomial
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

theorem column {s : ℕ} (hs : s ≤ 2) (i : ℕ) :
    L.HasReadings (L.frac s i) (read s i L.x L.y L.z L.e) := by
  have hm := L.pole_pos s L.Fp.le
  have hh := L.pole_pos s L.ep.le
  have hd : L.den = L.pole s L.F * (1 + L.F * L.y) ^ (2 - s) := L.cancel_dens hs _
  have hb : L.base = L.pole s L.e * (1 + L.e * L.y) ^ (2 - s) := L.cancel_dens hs _
  have hz : (N (if i < 2 then 1 else 0) : ℝ) =
      (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by
    rcases i with _|_|i <;> simp [N]
  have hp : 4 - 2 * s = (2 - s) * 2 := by omega
  have ht : (N (if i = 0 then 1 else 0) : ℝ) = (if i = 0 then 1 else 0) := by
    split <;> simp [N]
  have hu : (N (if i = 1 then 1 else 0) : ℝ) = (if i = 1 then 1 else 0) := by
    split <;> simp [N]
  refine ⟨(L.fracD s i L.Fp.le).differentiableAt,(L.fracD s i L.F1.le).differentiableAt,
    (L.fracD s i le_rfl).differentiableAt,?_,?_,?_,?_⟩
  all_goals
    simp only [read,hd,hb,(L.low s i).1,(L.low s i).2,(L.center s i).1,(L.center s i).2,
      (L.high s i).1,(L.high s i).2,hz,ht,hu,hp,pow_mul]
    simp only [F,pole,rateAt,N,Nat.cast_one,Nat.cast_ofNat] at hm hh ⊢
    field_simp
    ring

end Site

end
end SPR.N9.Minor

