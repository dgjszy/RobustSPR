import SPR.N9.Quartet.NoFlat
import SPR.N9.Quintic.Terms

/-!
# The cubic coefficient of the original odd width, with quartic term retained
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


open Quintic (Terms)

def total := I.Z + I.Ω + L.u + L.v

def defect := 2 * I.q - I.cost

def load := I.g₀ * (1 + (L.p - L.v) * I.j) ^ 2 * (1 + (L.p - L.v) * I.q) ^ 2

def loss := I.defect + I.load

theorem third :
    I.W = L.W.coeff 3 + (1 + L.W.coeff 4) * I.total - I.β - L.x - L.y := by
  have h := ((Terms.four I.β I.W L.x L.y).scale (-1)).plus
    ((Terms.four I.Z I.Ω L.u L.v).scale (1 + L.W.coeff 4))
  have he : L.W =
      C (-1) * ((X - C I.β) * (X - C I.W) * (X - C L.x) * (X - C L.y)) +
      C (1 + L.W.coeff 4) * ((X - C I.Z) * (X - C I.Ω) * (X - C L.u) * (X - C L.v)) := by
    apply Polynomial.funext
    intro t
    rw [I.gap]
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,Frame.U,Frame.V]
    ring
  have hc := h.next
  rw [←he] at hc
  rw [hc]
  unfold total
  ring

theorem small_start : L.u - I.β < L.x - L.v := by
  have h := L.odd.mono L.up.le L.uv.le
  have e {t : ℝ} (ht : t = L.u ∨ t = L.v) :
      L.W.eval t = (t - I.β) * (L.x - t) * ((I.W - t) * (L.y - t)) := by
    rw [I.gap,Frame.U,Frame.V]
    rcases ht with rfl|rfl <;> ring
  rw [e (Or.inl rfl),e (Or.inr rfl)] at h
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  have hy := sub_pos.mpr L.vy
  have hh : (I.W - L.v) * (L.y - L.v) < (I.W - L.u) * (L.y - L.u) :=
    (mul_lt_mul_of_pos_right (sub_lt_sub_left L.uv _) hy).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left L.uv _) (sub_pos.mpr (L.uv.trans (L.vp.trans I.pW))))
  have hb := mul_pos (sub_pos.mpr I.βu) (sub_pos.mpr L.ux)
  have he := lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hh hb).trans_le h)
    (mul_pos hw hy).le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr L.uv).le
  linarith only [he]

end Plot

end
end SPR.N9.Quartet

