import SPR.N9.ArcPair.Payment
import SPR.N9.ArcPair.Ratio

/-!
# Two terminal prices from the same pair of concave functions
-/
namespace SPR.N9.ArcPair
noncomputable section
variable {k p q N δ j l h γ : ℝ} {f g : ℝ → ℝ}


structure Readings (Z H G x y : ℝ) : Prop where
  left : 0 < x
  step : x < y
  end_lt : y < Z
  first_pos : 0 < H
  second_pos : 0 < G
  bend : Bend Z H G x y
  rise : arc Z H G x < arc Z H G y

theorem readings (hk : 0 < k) (hp : p < N) (hm : N < δ) (hq : δ < q)
    (hj : j < p) (hl : q < l) (hh : h < j) (hg : γ < j)
    (hf : Supported p q f) (hb : Supported p q g)
    (ep : gap k f g (late h γ j l) N δ p = 0)
    (eq : gap k f g (late h γ j l) N δ q = 0)
    (hmin : IsLocalMin (gap k f g (late h γ j l) N δ) q) :
    Readings (l - j) (j - h) (j - γ) (p - j) (q - j) := by
  have hpq := hp.trans (hm.trans hq)
  obtain ⟨hs, hb'⟩ := contact hk hp hm hq hf hb (rate (hj.trans hpq)) ep eq hmin
  have hu := sub_pos.mpr hj
  have hv := sub_lt_sub_right hpq j
  have hz := sub_lt_sub_right hl j
  have hc : Bend (l - j) (j - h) (j - γ) (p - j) (q - j) := by
    unfold Bend
    dsimp only
    rw [sub_sub_sub_cancel_right]
    exact hb'
  exact ⟨hu,hv,hz,sub_pos.mpr hh,sub_pos.mpr hg,hc,hs⟩

theorem Readings.products {Z H G x y : ℝ} (R : Readings Z H G x y) :
    2 * H * G < x * y ∧ 4 * (Z - y) * (H * G) ≤ x * y * Z :=
  ⟨twice R.left R.step R.end_lt R.first_pos R.second_pos R.bend R.rise,
   charge R.left R.step R.end_lt R.first_pos R.second_pos R.bend⟩

theorem both (hk : 0 < k) (hp : p < N) (hm : N < δ) (hq : δ < q)
    (hj : j < p) (hl : q < l) (hh : h < j) (hg : γ < j)
    (hf : Supported p q f) (hb : Supported p q g)
    (ep : gap k f g (late h γ j l) N δ p = 0)
    (eq : gap k f g (late h γ j l) N δ q = 0)
    (hmin : IsLocalMin (gap k f g (late h γ j l) N δ) q) :
    2 * (j - h) * (j - γ) < (p - j) * (q - j) ∧
    4 * (l - q) * ((j - h) * (j - γ)) ≤ (p - j) * (q - j) * (l - j) := by
  simpa only [sub_sub_sub_cancel_right] using
    (readings hk hp hm hq hj hl hh hg hf hb ep eq hmin).products

end
end SPR.N9.ArcPair
