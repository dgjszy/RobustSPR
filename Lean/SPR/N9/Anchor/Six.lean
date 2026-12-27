import SPR.N9.Anchor.Match
import SPR.N9.Anchor.Square

/-!
# Six pairs of increasing ratios for the other reading at b
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

theorem mmul {i j : ℝ} (h : L.b < i) (hj : i < j) : Match (L.m i) (L.m j) :=
  ⟨L.mp h,L.mm h hj⟩

theorem munit {i : ℝ} (h : L.b < i) : Match (L.m i) 1 := ⟨L.mp h,L.ml h⟩

theorem six : L.κ ≤
    (L.m L.d * L.m L.j * L.m L.z) * (L.m L.A * L.m L.N * L.m L.W) := by
  have h₁ := L.mmul L.bv L.vd
  have h₂ := L.mmul L.bv (L.vh.trans L.hj)
  have h₃ := L.mmul L.bq L.qz
  have h₄ := L.mmul L.bu L.uA
  have h₅ := L.mmul L.bu L.uN
  have h₆ := L.mmul L.bp L.pW
  have h₇ := L.munit L.bp
  have h₈ := L.munit L.bq
  have he := (((((h₁.mul h₂).mul h₃).mul ((h₄.mul h₅).mul h₆)).mul h₇).mul h₈).le
  simp only [mul_one] at he
  apply L.κ_bound.trans
  rw [sq]
  convert he using 1
  ac_rfl

theorem third :
    (1 + L.odds) * L.w L.c * L.w L.ξ ≤ L.F.eval L.b / L.E.eval L.b := by
  have ho := L.odds_pos
  have hc := L.wp (L.τa.trans L.ac) L.cb
  have hξ := L.wp L.τξ (L.ξπ.trans L.πb)
  apply le_of_mul_le_mul_left _ L.κ_pos
  rw [L.at_b]
  have he := mul_le_mul_of_nonneg_right L.six
    (mul_pos (mul_pos (add_pos zero_lt_one ho) hc) hξ).le
  convert he using 1
  ac_rfl

end Frame

end
end SPR.N9.Anchor

