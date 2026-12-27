import SPR.N9.Span45.Uniform

/-!
# A harmonic mean measured from the fourth weak root
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

private theorem maximize {H K A B : ℝ} (hk : 0 < K) (hh : K < H)
    (win : ∀ t, K < t → t < H → (H - t) * (t - K) * A < t^2 * B) :
    (H-K)^2*A < 4*H*K*B := by
  have hp := hk.trans hh
  have hs := add_pos hp hk
  have ht : K < 2*H*K/(H+K) := by
    rw [lt_div_iff₀ hs]
    linarith only [mul_lt_mul_of_pos_right hh hk]
  have hw : 2*H*K/(H+K) < H := by
    rw [div_lt_iff₀ hs]
    linarith only [mul_lt_mul_of_pos_right hh hp]
  have he := win _ ht hw
  field_simp at he
  nlinarith only [he]

theorem harmonic (h : L.k < L.h) :
    (L.h-L.k)^2*(L.fee*(L.p-L.v)*(L.d-L.u)*L.len*(L.d-L.v)) <
      4*(L.h-L.d)*(L.k-L.d)*
        ((L.h-L.v)*(L.p-L.u)*(L.k-L.u)*((L.d-L.u)+(L.d-L.v))) := by
  rw [show L.h-L.k = (L.h-L.d)-(L.k-L.d) by ring]
  apply maximize (sub_pos.mpr (L.dx.trans L.xk)) (sub_lt_sub_right h _)
  intro z hz zh
  have I : L.Inside (z+L.d) := ⟨by linarith only [hz],by linarith only [zh]⟩
  linarith only [I.uniform]

end
end SPR.N9.Across45.Layout
