import SPR.N9.Slant.Unpack
import SPR.N9.Slant.Scale

/-!
# Decoding the common correction on the whole mixed domain
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)


namespace Test

set_option maxHeartbeats 800000 in
-- Expanding the common determinant to match the two scaled factors.
theorem decode {h u t V z : ℝ} (hp : 0 ≤ h) (h1 : h < 1) (up : 0 ≤ u)
    (u1 : u < 1) (tp : 0 ≤ t) (t1 : t < 1) (vp : 0 ≤ V) (zp : 0 ≤ z)
    {x n a b w k D : ℝ} (he : x = t * V) (hn : n = x * (1 + z)) (ha : a = 2 + V)
    (hk : x = a * k) (hw : u * x = a * w) (hb : u * V = a * b)
    (hh : 0 < H h t b (tilt u t a))
    (hd : H h t b (tilt u t a) * D = L h t b (tilt u t a) n x w)
    (hl : (1 - h) * (1 - t) * x * z ≤ 1) : 0 ≤ total h t n x w k D := by
  have hc := evaluated hp h1 up u1 tp t1 vp zp
  simp only [form,N,Nat.cast_one,Nat.cast_ofNat,← he,← hn,← ha,
    show u + (1 - u) = 1 by ring,one_pow,mul_one] at hc
  have hh' := hscale h u t V a b hb
  have hl' := lscale h u t V a b n x w D hb hw hd
  have hx : 0 ≤ x := he.symm ▸ mul_nonneg tp vp
  have ha' : 0 < a := by linarith only [ha,vp]
  have hm : 0 ≤ 1728 * x ^ 3 * a ^ 6 * z * u * (1 - u) * (1 - h) ^ 4 * (1 - t) ^ 5 *
      (1 - (1 - h) * (1 - t) * x * z) := by
    have := sub_pos.mpr u1
    have := sub_pos.mpr h1
    have := sub_pos.mpr t1
    have := sub_nonneg.mpr hl
    positivity
  have ht := hm.trans (sub_nonneg.mp hc)
  unfold H₃ coeff priceD tilt at hh'
  unfold L₃ delta coeff priceD tilt at hl'
  rw [hh',hl',hw] at ht
  apply nonneg_of_mul_nonneg_right _ (mul_pos (pow_pos ha' 7) hh)
  rw [← packed h t x n a w k D _ hk]
  exact ht

end Test

end
end SPR.N9.Slant

