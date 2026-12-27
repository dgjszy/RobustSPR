import SPR.N9.Radial.Lift

/-!
# The common area floor without a square root in the conclusion
-/
namespace SPR.N9.Radial
noncomputable section

namespace Radius
variable {h D i t R j : ℝ} (P : Radius h D i t R j)
include P

def inner (h D i t R j : ℝ) : Prop :=
  (h+D)*(t+R+j)^2 ≤ (h+D+i)^3

theorem inside {f : Form ℝ} (hs : scale f) (good : cone f true)
    (hi : inner h D i t R j) : 0 ≤ f h D i t R j := by
  obtain ⟨x,hx,he⟩ := P.root
  have hd := P.dp
  have hb := P.bp
  unfold inner at hi
  rw [cube he] at hi
  have hu := le_of_mul_le_mul_left hi hd
  have hn : 0 < (h+D)*(1+x)^3 := by positivity
  have hm : t+R+j ≤ (h+D)*(1+x)^3 := by nlinarith only [hu,hn,hb]
  apply P.lift hs good hx he ((one_le_div hb).mpr hm)
  simp only [if_true,mul_one,mul_div_cancel₀ _ hb.ne']

theorem outside {f : Form ℝ} (hs : scale f) (good : cone f false)
    (hi : (h+D+i)^3 ≤ (h+D)*(t+R+j)^2) : 0 ≤ f h D i t R j := by
  obtain ⟨x,hx,he⟩ := P.root
  have hd := P.dp
  have hb := P.bp
  rw [cube he] at hi
  have hu := le_of_mul_le_mul_left hi hd
  have hn : 0 < (h+D)*(1+x)^3 := by positivity
  have hm : (h+D)*(1+x)^3 ≤ t+R+j := by nlinarith only [hu,hn,hb]
  apply P.lift hs good hx he ((one_le_div hn).mpr hm)
  simp only [Bool.false_eq_true,if_false,mul_one,mul_div_cancel₀ _ hn.ne']

end Radius

end
end SPR.N9.Radial
