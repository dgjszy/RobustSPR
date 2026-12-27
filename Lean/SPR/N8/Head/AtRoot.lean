import SPR.N8.Head.Layout
import SPR.N8.Head.Read

/-!
# Evaluating the upper corner at the first weak odd root

The odd summand vanishes. Expand the two quartics, retaining all
leading coefficients. The resulting product estimate compares the
actual roots of the two upper endpoints at a common physical scale.
-/

namespace SPR.N8.Head

open Polynomial SPR.General SPR.General.RadiusBound View Middle

noncomputable section

variable {a b u v c r s h l α β g δ j k n : ℝ} {P F J S : ℝ[X]}

private theorem product_bound (hp : Four P r s h l) (hf : Four F α β g δ)
    (hp₀ : 0 < P.eval 0) (hf₀ : 0 < F.eval 0) (hr : 0 < r) (hα : 0 < α)
    (hrc : r < c) (hαc : α < c) (hcu : c < u) (huv : u < v)
    (hvk : v < k) (hkg : k < g) (hgj : g ≤ j) (hgn : g < n)
    (huβ : u < β) (hvs : v < s) (hkh : k ≤ h) (hjl : j < l) (hnδ : n < δ) :
    P.leadingCoeff * F.leadingCoeff * ((c-r)*(g-c)*(j-c)) *
      ((v-c)*(u-c)) * ((c-α)*(k-c)*(n-c)) ≤ P.eval c * F.eval c := by
  have hn : P ≠ 0 := by intro h; simp [h] at hp₀
  have hm : F ≠ 0 := by intro h; simp [h] at hf₀
  have ht := (hp.top hp₀ hr).1
  have ht' := (hf.top hf₀ hα).1
  have hcv := hcu.trans huv
  have hck := hcv.trans hvk
  have hcg := hck.trans hkg
  have h₁ := sub_pos.mpr hrc
  have h₂ := sub_pos.mpr hcg
  have h₃ := sub_pos.mpr (hcg.trans_le hgj)
  have h₄ := sub_pos.mpr hcv
  have h₅ := sub_pos.mpr hcu
  have h₆ := sub_pos.mpr hαc
  have h₇ := sub_pos.mpr hck
  have h₈ := sub_pos.mpr (hcg.trans hgn)
  have h₉ := sub_pos.mpr (hck.trans_le hkh)
  have h₁₀ := sub_pos.mpr (hcv.trans hvs)
  have h₁₁ := sub_pos.mpr (hcu.trans huβ)
  have h₁₂ := sub_pos.mpr ((hcg.trans_le hgj).trans hjl)
  have h₁₃ := sub_pos.mpr ((hcg.trans hgn).trans hnδ)
  rw [hp.factor hn,hf.factor hm]
  calc
    _ ≤ P.leadingCoeff * F.leadingCoeff * ((c-r)*(g-c)*(l-c)) *
        ((s-c)*(β-c)) * ((c-α)*(h-c)*(δ-c)) := by gcongr
    _ = _ := by ring

private theorem cancel (hs : Split S J u v)
    (ht : 0 < J.coeff 4) (hrc : r < c) (hcu : c < u) (huv : u < v)
    (hcg : c < g) (hgj : g ≤ j)
    (hp : J.coeff 4 * ((c - r) * (g - c) * (j - c)) * ((v - c) * (u - c)) *
      ((c - α) * (k - c) * (n - c)) ≤ S.eval c)
    (hc : value J r g j c < J.coeff 4 * ((c - a) + (c - b))) :
    (c-α)*(k-c)*(n-c) < ((c-a)+(c-b))*(u-c)*(v-c) := by
  have h₁ := mul_pos (mul_pos (sub_pos.mpr hrc) (sub_pos.mpr hcg))
    (sub_pos.mpr (hcg.trans_le hgj))
  have h₂ := mul_pos (sub_pos.mpr (hcu.trans huv)) (sub_pos.mpr hcu)
  rw [value,div_lt_iff₀ h₁] at hc
  rw [hs.factor] at hp
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos ht h₁) h₂).le
  linarith only [hp,mul_lt_mul_of_pos_right hc (sq_pos_of_pos h₂)]

/-- The price at c from the common upper spectrum. -/
theorem at_root {K : Box 8} {W : Witness K} {d : Bool} {x y m : ℝ}
    (z : Layout W d a b u v x y r c s m h j l) (hf : Four P r s h l) (hp : 0 < P.eval 0)
    (hs : Split S J u v) (ht : S.coeff 8 = P.coeff 4 * (E K d true).coeff 4)
    (he : S.eval c = P.eval c * (E K d true).eval c)
    (ha : value J r (W.band d 4 true) j a * (c - a) < value J r (W.band d 4 true) j b * (c - b))
    (hy : value J r (W.band d 4 true) j y < value J r (W.band d 4 true) j x) :
    (c - W.band d 0 true) * (W.band d 3 true - c) * (W.band d 5 true - c) <
      ((c-a)+(c-b))*(u-c)*(v-c) := by
  have h₀ := E_zero W.stable d true
  have h₁ := W.even_four d true
  have h₂ := W.band_pos d 0 true
  obtain ⟨hp',ep⟩ := hf.top hp z.first
  obtain ⟨hf',ef⟩ := h₁.top h₀ h₂
  have htop := hs.top.trans ht
  rw [ep,ef] at htop
  have hpos := htop.trans_gt (mul_pos hp' hf')
  have hrc := z.ra.trans (z.ab.trans z.bc)
  have hyg := z.ym.trans z.mg
  have hcg := z.cx.trans (z.xy.trans hyg)
  apply cancel hs hpos hrc z.cu z.uv hcg z.gj
  · rw [he,htop]
    exact product_bound hf h₁ hp h₀ z.first h₂ hrc (z.fb.trans z.bc) z.cu z.uv
      z.vk (W.band_lt d (by decide)) z.gj (W.band_lt d (by decide))
      z.uf z.vs ((W.band_lt d (by decide)).le.trans z.third) z.jl (W.band_lt d (by decide))
  · exact cap hs.degree hpos.le (hs.ray.nonneg _ z.first.le)
      (hs.ray.nonneg _ (W.band_pos d 4 true).le) z.ra z.ab z.bc z.cx z.xy hyg z.gj ha hy

end
end SPR.N8.Head
