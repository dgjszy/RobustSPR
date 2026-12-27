import SPR.N9.ArcPair.Late

/-!
# From a tangent bound to the product of the last two distances
-/
namespace SPR.N9.ArcPair
noncomputable section
variable {x y Z H G : ℝ}

def Bend (Z H G x y : ℝ) :=
  let d := slope Z H G y
  let e := arc Z H G x - arc Z H G y + (y - x) * d
  0 < e → 0 < d ∧ 4 * arc Z H G y * e < (y - x) ^ 2 * d ^ 2

theorem sharp_bill (hx : 0 < x) (h : x < y)
    (b : Bend Z H G x y) (he : x * y ^ 2 < Z * H * G) :
    0 < slope Z H G y ∧
      4 * arc Z H G y * (Z * H * G - x * y ^ 2) < x * y ^ 2 * slope Z H G y ^ 2 := by
  have hy := hx.trans h
  have ht := mul_pos hx (sq_pos_of_pos hy)
  have hp := sub_pos.mpr he
  have hd := sq_pos_of_pos (sub_pos.mpr h)
  have hj := second (Z := Z) (H := H) (G := G) hx hy
  have hb := hj.symm ▸ (mul_pos hd hp)
  obtain ⟨ha, hc⟩ := b (pos_of_mul_pos_left hb ht.le)
  refine ⟨ha,?_⟩
  apply lt_of_mul_lt_mul_left _ hd.le
  calc
    _ = 4 * arc Z H G y * ((y - x) ^ 2 * (Z * H * G - x * y ^ 2)) := by ring
    _ = 4 * arc Z H G y * (arc Z H G x - arc Z H G y + (y - x) * slope Z H G y) *
        (x * y ^ 2) := by
      rw [← hj, mul_assoc (4 * arc Z H G y)]
    _ < _ := by convert mul_lt_mul_of_pos_right hc ht using 1; ring

theorem bill (hx : 0 < x) (h : x < y) (hz : y < Z) (hh : 0 < H) (hg : 0 < G)
    (b : Bend Z H G x y) (he : x * y ^ 2 < Z * H * G) :
    4 * (Z - y) * (Z * H * G - x * y ^ 2) < x * y * (Z - 2 * y) ^ 2 := by
  have hy := hx.trans h
  have hw := hy.trans hz
  have ht := mul_pos hx (sq_pos_of_pos hy)
  have hp := sub_pos.mpr he
  obtain ⟨ha,h₀⟩ := sharp_bill hx h b he
  have hn : slope Z H G y < Z - 2 * y := by
    unfold slope
    linarith only [hh, hg, div_pos (mul_pos (mul_pos hw hh) hg) (sq_pos_of_pos hy)]
  have h₁ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn ha.le (show (2:ℕ) ≠ 0 by decide)) ht
  have h₂ := mul_lt_mul_of_pos_right (floor hh hg hy hz) hp
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [h₂, h₀, h₁]

theorem charge (hx : 0 < x) (h : x < y) (hz : y < Z) (hh : 0 < H) (hg : 0 < G)
    (b : Bend Z H G x y) : 4 * (Z - y) * (H * G) ≤ x * y * Z := by
  have hy := hx.trans h
  have hw := hy.trans hz
  rcases lt_or_ge (x * y ^ 2) (Z * H * G) with h₁|h₁
  · apply le_of_mul_le_mul_left _ hw
    linarith only [bill hx h hz hh hg b h₁]
  · apply le_of_mul_le_mul_left _ hw
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hz).le,
      mul_nonneg (mul_pos hx hy).le (sq_nonneg (Z - 2 * y))]

theorem twice (hx : 0 < x) (h : x < y) (hz : y < Z) (hh : 0 < H) (hg : 0 < G)
    (b : Bend Z H G x y) (hs : arc Z H G x < arc Z H G y) : 2 * H * G < x * y := by
  have hy := hx.trans h
  have hw := hy.trans hz
  apply lt_of_mul_lt_mul_left _ hw.le
  rcases lt_or_ge (2 * y) Z with a|a
  · linarith only [charge hx h hz hh hg b,
      mul_lt_mul_of_pos_right a (mul_pos hh hg)]
  · have h₁ := mul_pos (sub_pos.mpr hs) (mul_pos hx hy)
    rw [first hx hy] at h₁
    have h₂ := pos_of_mul_pos_right h₁ (sub_pos.mpr h).le
    linarith only [h₂, mul_le_mul_of_nonneg_right a (mul_pos hx hy).le,
      mul_pos (add_pos (add_pos hh hg) hx) (mul_pos hx hy)]

end
end SPR.N9.ArcPair
