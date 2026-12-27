import SPR.N9.CubicCut.Sign

/-!
# Map a bounded interval onto the positive half-line
-/
namespace SPR.N9.CubicCut
noncomputable section

open SPR.N8

def B (t e k d m : ℝ) := 2*e+k+m*t+d*t^2
def C (t e k m : ℝ) := e+2*k+m*t
def poly (e b c k u : ℝ) := e*u^3+b*u^2+c*u+k

theorem pulled {w t : ℝ} (hw : 0 < w) (ht : w < t) (e k d m : ℝ) :
    poly e (B t e k d m) (C t e k m) k (w/(t-w)) =
    t*(w/(t-w))*(1+w/(t-w)) * (m+(e/(t-w)+k/w+d*w)) := by
  have hd := sub_pos.mpr ht
  unfold poly B C
  field_simp
  ring

theorem switch {w t : ℝ} (hw : 0 < w) (ht : w < t) (e k d m : ℝ) :
    m+(e/(t-w)+k/w+d*w) < 0 ↔
      poly e (B t e k d m) (C t e k m) k (w/(t-w)) < 0 := by
  have hu := div_pos hw (sub_pos.mpr ht)
  have hp := mul_pos (mul_pos (hw.trans ht) hu) (add_pos one_pos hu)
  rw [pulled hw ht]
  conv_rhs => rhs; rw [← mul_zero (t*(w/(t-w))*(1+w/(t-w)))]
  exact (mul_lt_mul_iff_right₀ hp).symm

theorem strip {t : ℝ} (ht : 0 < t) (e k d m : ℝ) :
    (∃ w, 0 < w ∧ w < t ∧ m+(e/(t-w)+k/w+d*w) < 0) ↔
    ∃ u, 0 < u ∧ poly e (B t e k d m) (C t e k m) k u < 0 := by
  constructor
  · rintro ⟨w,hw,hv,h⟩
    exact ⟨_,div_pos hw (sub_pos.mpr hv),(switch hw hv e k d m).mp h⟩
  rintro ⟨u,hu,h⟩
  have he := add_pos one_pos hu
  have hw := div_pos (mul_pos ht hu) he
  have hv : t*u/(1+u) < t := (div_lt_iff₀ he).mpr (by linarith only [ht])
  have hz : t*u/(1+u)/(t-t*u/(1+u)) = u := by
    rw [div_eq_iff (sub_pos.mpr hv).ne']
    field_simp
    ring
  exact ⟨_,hw,hv,(switch hw hv e k d m).mpr (by rwa [hz])⟩

end
end SPR.N9.CubicCut
