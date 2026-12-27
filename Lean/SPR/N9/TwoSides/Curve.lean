import SPR.N9.TwoSides.Price

/-!
# The two residues along the full interval between the common marks
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open SPR.N8

variable (D : Frame)

def roomAt (o t : ℝ) :=
  1 - D.zeroShare o * ((D.ρ - o) / (t - o)) - D.poleShare o * ((D.c - D.ρ) / (D.c - t))

private theorem rewrite_price {o t : ℝ} (ho : o < t) (ht : t < D.c) :
    D.reading o t = TwoSides.head D.ρ (D.r + D.s + D.π - D.c - o) o D.c
      ((D.r - o) * (D.s - o) * (D.π - o) / (D.c - o))
      ((D.c - D.r) * (D.s - D.c) * (D.π - D.c) / (D.c - o)) t := by
  unfold reading TwoSides.head
  rw [D.short_split ho ht, div_div, div_div]

theorem curve {o t : ℝ} (ho : o < D.a) (ha : D.a < t) (hb : t < D.b) :
    TwoSides.defect D.a D.b t (D.reading o D.a) (D.reading o D.b) (D.reading o t) =
      (D.b - D.a) * (t - D.a) * (D.b - t) * D.roomAt o t := by
  rw [D.rewrite_price ho (D.ab'.trans D.bc), D.rewrite_price (ho.trans D.ab') D.bc,
    D.rewrite_price (ho.trans ha) (hb.trans D.bc), TwoSides.split ho ha hb D.bc]
  unfold roomAt zeroShare poleShare
  simp only [div_div, mul_assoc]

theorem room_continuous {o : ℝ} (ho : o < D.a) :
    ContinuousOn (D.roomAt o) (Set.Icc D.a D.b) := by
  have h₀ : ∀ t ∈ Set.Icc D.a D.b, t - o ≠ 0 :=
    fun _ ht => (sub_pos.mpr (ho.trans_le ht.1)).ne'
  have h₁ : ∀ t ∈ Set.Icc D.a D.b, D.c - t ≠ 0 :=
    fun _ ht => (sub_pos.mpr (ht.2.trans_lt D.bc)).ne'
  unfold roomAt
  exact (continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) h₀))).sub
    (continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub continuousOn_id) h₁))

end
end SPR.N9.Twelve.Frame
