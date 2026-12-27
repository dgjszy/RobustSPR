import SPR.N9.Middle66.Account

/-!
# Tight chord and the original two endpoint contributions
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I}
open Late66 Twin66.Gaps
variable (T : Marked L)
variable (K : Remainder P) (R : Roots P)

def reduced (G : Gaps) (κ : ℝ) := G.X*G.Y*(κ-G.q)*(1+G.e*κ)

theorem corrected : Chord66.reduced R ≤ reduced (T.distances I) (Marked.κ R) := by
  let G := T.distances I
  have hh : (L.u-I.β)/(R.b-L.u) ≤ (L.u-I.β)*(Marked.κ R) := by
    rw [Marked.κ,mul_one_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr I.βu.le)
      (sub_pos.mpr (L.vp.trans R.pb)) (sub_le_sub_left L.uv.le _)
  rw [reduced,Chord66.reduced,T.e_eq]
  have he : G.X*G.Y = L.V L.v := by
    simp only [G,Marked.distances,Frame.V]
    ring
  change _ ≤ G.X*G.Y*Chord66.epsilon R*(1+_)
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hh _)
    (mul_pos (L.leftV L.vx) (Chord66.eps_pos R)).le

include K in
theorem tight :
    let G := T.distances I
    G.R*(G.R-reduced G (Marked.κ R)) ≤ G.M^2*G.leading+G.constant+normalized T I := by
  obtain ⟨B⟩ := Twin66.quotient L
  have hh := Chord66.tight R K B.read
  have he : I.Y L.v = weight T I := rfl
  rw [he,←T.radius I] at hh
  apply le_of_mul_le_mul_right _ (weight_pos T I)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (corrected T R) _) (T.distances I).Rp.le) (weight_pos T I).le)
    (hh.trans (sums T I B))

end
end SPR.N9.Middle66
