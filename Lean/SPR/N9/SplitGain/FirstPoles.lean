import SPR.N9.SplitGain.Tilt
import SPR.N9.SplitGain.Read
import SPR.N9.PolePair.Primary

/-!
# The low residues and the high pair supplied by the tilted comparison
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open PolePair

def P₁ := SplitGain.low L.r L.c L.s L.d L.k L.h * value L.u L.v L.ξ L.A L.r
def P₂ := -(second L.r L.c L.s L.d L.k L.h * value L.u L.v L.ξ L.A L.s)
def scale₀ (t : ℝ) := (t - L.d) * fraction t L.c L.r L.s / (L.h - L.k)

theorem P₁p : 0 < L.P₁ := by
  have h₁ := positive_ψ (L.rv.trans L.vd) L.dk L.kh
  have h₂ := wp L.ru.ne L.rv.ne
  have h₃ := L.ru.trans (L.ui.trans L.iA)
  exact mul_pos (mul_pos (div_pos (mul_pos L.rp (sub_pos.mpr L.rc)) (sub_pos.mpr L.rs)) h₁)
    (div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr L.rξ) (sub_neg.mpr h₃)) h₂)

theorem P₂p : 0 < L.P₂ := by
  have h₁ := positive_ψ (L.sv.trans L.vd) L.dk L.kh
  have h₂ := wp L.su.ne L.sv.ne
  have h₃ := L.su.trans (L.ui.trans L.iA)
  apply neg_pos.mpr
  exact mul_neg_of_pos_of_neg
    (mul_pos (div_pos (mul_pos (L.rp.trans L.rs) (sub_pos.mpr L.cs)) (sub_pos.mpr L.rs)) h₁)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr L.ξs) (sub_neg.mpr h₃)) h₂)

theorem scaled {t : ℝ} (ht : L.v < t) :
    L.scale₀ t * value L.u L.v L.ξ L.A t * (t - L.u) =
      tilt L.c L.r L.s L.v L.d t * ((t - L.ξ) / (t - L.u)) *
      ((t - L.A) / (t - L.v)) / (L.h - L.k) := by
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (L.uv.trans ht)
  rw [scale₀,value,M,PolePair.W,tilt]
  field_simp

theorem high₀ :
    ∃ S : Atom L.u L.k L.h, Cut L.u L.v L.r L.s L.k
      (fun t ↦ L.scale₀ L.k * (M L.ξ L.A t / (L.k - t)) +
        (-L.scale₀ L.h) * (M L.ξ L.A t / (L.h - t))) S.f S.m (S.next L.v) := by
  have hp := (change L.rp.le L.rc L.cs L.sv L.vd L.dh).1
  have hq := sub_pos.mpr L.kh
  have aux {x y : ℝ} (hx : x < y) (hy : y < L.k) :
      0 < (L.h - x) / (L.h - y) ∧ (L.h - x) / (L.h - y) < (L.k - x) / (L.k - y) := by
    have h₁ := sub_pos.mpr (hy.trans L.kh)
    have h₂ := sub_pos.mpr hy
    refine ⟨div_pos (sub_pos.mpr (hx.trans (hy.trans L.kh))) h₁,
      (div_lt_div_iff₀ h₁ h₂).mpr ?_⟩
    linarith only [mul_pos (sub_pos.mpr hx) hq]
  obtain ⟨h₁,h₂⟩ := aux L.ξu (L.uv.trans L.vk)
  obtain ⟨h₃,h₄⟩ := aux L.Av L.vk
  apply principal _ _ L.uv L.vk L.kh
  · apply pos_of_mul_pos_left _ (sub_pos.mpr (L.uv.trans L.vh)).le
    rw [L.scaled L.vh]
    exact div_pos (mul_pos (mul_pos hp h₁) h₃) hq
  rw [L.scaled L.vh,L.scaled L.vk]
  apply (div_lt_div_iff_of_pos_right hq).mpr
  exact mul_lt_mul (mul_lt_mul L.tilted h₂.le h₁ (hp.trans L.tilted).le) h₄.le h₃
    (mul_pos (hp.trans L.tilted) (h₁.trans h₂)).le

end Frame

end
end SPR.N9.SplitGain

