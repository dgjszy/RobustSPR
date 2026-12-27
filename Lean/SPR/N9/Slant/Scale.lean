import SPR.N9.Slant.Scalar

/-!
# Scaling the two pole estimates and their common multiplier
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)


namespace Test

theorem hscale (h u t V a b : ℝ) (hb : u * V = a * b) :
    3 * t * (coeff h t * a ^ 2 + (3 * coeff h t - 1) * (u * V) * a + priceD h t * (u * V) ^ 2)+
      tilt u t a * a ^ 2 * H₃ h t = a ^ 2 * H h t b (tilt u t a) := by
  rw [hb,H,H₂]
  ring

theorem lscale (h u t V a b n x w D : ℝ) (hb : u * V = a * b) (hw : u * x = a * w)
    (hd : H h t b (tilt u t a) * D = L h t b (tilt u t a) n x w) :
    3 * (t ^ 3 * ((3 - h * t) * a + 3 * (u * V) * (2 - h * t)) * a -
      t ^ 2 * (2 * (u * V) + h * t * a) * delta h n x * a+
      priceD h t * (a + u * V) * (a * (n * x) - u * x * ((n + x) - (1 - h) * (n * x))))+
      tilt u t a * a ^ 2 * L₃ h t (delta h n x) =
        a ^ 2 * H h t b (tilt u t a) * D := by
  rw [hb,hw,mul_assoc (a ^ 2) _ D,hd,L,L₂,cost]
  ring

end Test

end
end SPR.N9.Slant

