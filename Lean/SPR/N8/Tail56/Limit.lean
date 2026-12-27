import SPR.N8.Tail56.Rate
import SPR.N8.Tail56.Weight

/-!
# Turning the derivative bounds into a linear constraint on the height
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

def gamma (b : Bool) (w : ℝ) :=
  if b then 1 / (1 - w) else 2 / (5 * w) + w / (1 - w)

theorem limit (B : Data) (h : Touch B false) (hl : 2 * B.m < B.l) :
    height B * (gamma (fast B) (w B) + eta B) ≤ 1 := by
  have ht := invHeight B h
  rw [mul_comm,← le_div_iff₀ (height_pos B)]
  apply le_trans _ ht.le
  cases hb : fast B
  · obtain ⟨I⟩ := B.interp
    have hs := slowRate I ((choice B _ hb.symm).2 rfl)
      (show 0 < B.H.eval B.m from
        (show 0 < B.H.eval B.m ∧ B.S B.L B.m+B.δ*B.X B.m*B.E.eval B.m = 0 from h).1) hl
    simp only [gamma,Bool.false_eq_true,if_false]
    linarith only [hs]
  · have hh := (choice B _ hb.symm).1 rfl
    have hs : 2 < B.m*B.L.rate B.m := by
      rw [Twin.Pair.rate,← mul_div_assoc,lt_div_iff₀ (val_pos B)]
      unfold Twin.Pair.val Twin.quad
      linarith only [hh]
    have he : 1/(1-w B) = 1+w B/(1-w B) := by
      have := sub_pos.mpr ((wz B).trans (z1 B))
      field_simp
      ring
    rw [gamma,if_pos rfl,he]
    linarith only [hs,div_pos (mul_pos zero_lt_two B.ypos) (sub_pos.mpr B.ym)]

end
end SPR.N8.Tail56
