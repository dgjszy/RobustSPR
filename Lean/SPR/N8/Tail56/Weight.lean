import SPR.N8.Tail56.Window
import SPR.N8.Tail56.Upper
import SPR.N8.Tail56.Relative
import SPR.N8.Tail56.Compare

/-!
# The coefficient on the derivative at m is strictly positive
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

def bound (B : Data) := w B/(z B-w B)-z B/(1-z B)

include I in
theorem weight (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m) (hj : B.m < B.j) :
    bound B < 2 - mean B.D B.p := by
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  have h₁ := secondDistance R hs hm hj
  have hg := I.po
  have hp := B.ppos
  have hl := B.lpos
  have hu := B.pm'
  have ht : z B < B.m/I.Ω := div_lt_div_of_pos_left hu hg I.op
  have he : B.m/I.Ω*(B.m/I.Ω-1) < 5*w B := by
    unfold w
    field_simp
    linarith only [h₁]
  apply upper (zp B) (z1 B) (wp B) (wz B) ht he (mean_le B.dw B.dd hp)
  rw [show 2*(B.m/I.Ω)/(B.m/I.Ω-z B) = 2*B.p/(B.p-I.Ω) by
    have := I.kp
    unfold z
    field_simp]
  exact rel I

theorem positive (hm : 0 < B.H.eval B.m) (hj : B.m < B.j) :
    0 < (meter I (fast B)).c := by
  cases h : fast B
  · have hs := (choice B _ h.symm).2 rfl
    have hh := weight I hs hm hj
    have h₁ := div_pos (wp B) (sub_pos.mpr (wz B))
    have h₂ := sub_pos.mpr (z1 B)
    change 0 < 1+(2-mean B.D B.p)*(1-z B)/z B
    unfold bound at hh
    have hh' : -(z B)/(1-z B) < 2-mean B.D B.p := by
      rw [neg_div]
      linarith only [hh,h₁]
    rw [div_lt_iff₀ h₂] at hh'
    have hz := zp B
    field_simp
    linarith only [hh']
  · let T := meter I true
    rw [(T.fast_eq rfl).2.1]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (T.kpos rfl) (sub_pos.mpr T.z1).le)

end
end SPR.N8.Tail56
