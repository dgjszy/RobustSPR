import SPR.N9.Power66.Box

/-!
# The actual harmonic interval for the relative height loss
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

def U (l : ℝ) := (1-l)*(2-l)
def A (G : Gaps) := C G-G.ℓ/U G.ℓ
def D (G : Gaps) := 2-G.ℓ*G.H
def coord (G : Gaps) := G.δ*D G/(1-G.ℓ*G.H)
def v (G : Gaps) := G.Y*(1-time G)+time G
def t₀ (G : Gaps) := 1-time G+G.ℓ*time G
def cash (G : Gaps) (j : ℕ) :=
  A G + (2-j:ℝ)*(1-time G)-3*time G/5 - G.δ*(1-time G)/(2-G.ℓ)
def ceiling (big : Bool) (l : ℝ) := extra big l/(4*(1-l))

theorem vp (G : Gaps) : 0 < v G := add_pos
  (mul_pos G.yp (sub_pos.mpr (time_one G))) (time_pos G)
theorem tp (G : Gaps) : 0 < t₀ G := add_pos (sub_pos.mpr (time_one G)) (mul_pos G.lp (time_pos G))
theorem hp (G : Gaps) : 0 < 1-G.ℓ*G.H :=
  sub_pos.mpr ((mul_lt_of_lt_one_right G.lp G.h1).trans G.l1)
theorem dp (G : Gaps) : 0 < D G := by unfold D; linarith only [hp G]
theorem two (G : Gaps) : 0 < 2-G.ℓ := by linarith only [G.l1]
theorem up (G : Gaps) : 0 < U G.ℓ := mul_pos (sub_pos.mpr G.l1) (two G)
theorem inverse (G : Gaps) : coord G*(1-G.ℓ*G.H) = G.δ*D G :=
  div_mul_cancel₀ _ (hp G).ne'

include S in
theorem input : coord G ∈ Icc (0:ℝ) 1 := by
  refine ⟨(div_pos (mul_pos (Low66.dp G) (dp G)) (hp G)).le, (div_le_one (hp G)).mpr ?_⟩
  apply le_of_mul_le_mul_left _ G.hp
  unfold D
  linarith only [S.harmony,congrArg (fun x => (2-G.ℓ*G.H)*x) (delta_Y G)]

end
end SPR.N9.Power66
