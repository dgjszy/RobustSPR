import SPR.N9.Pivot.Nodes
import SPR.N9.Pivot.Discount
import SPR.N9.Pivot.Products

/-!
# Transfer from the third anchor to all earlier chords
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

/-- A regular physical spectrum normalized only by its even amplitude. -/
structure Fifth (L : Layout) (S p : ℝ[X]) (K m Z o : ℝ) : Prop extends Body L S p K,
    Edges L S, Values L S K (fun t ↦ m * (Z-t) * (o-t)) where
  nz : L.n < Z
  lz : L.l < Z
  no : L.n < o
  mp : 0 < m

namespace Fifth

variable {L : Layout} {S p : ℝ[X]} {K m Z o : ℝ} (h : Fifth L S p K m Z o)
local notation "G" => read p L.N L.n

include h

theorem dz : L.d < Z := L.dN.trans (L.Nn.trans h.nz)

theorem high (t : ℝ) (ht : t = 0 ∨ t = L.d ∨ t = Z) :
    p.eval t * (L.v-t)^2 * (L.u-t)^2 = evenProduct L t := by
  have he : S.eval t = K * evenProduct L t := by
    rcases ht with rfl|rfl|rfl
    · exact h.zero
    · exact h.center
    rw [h.full,sub_self,mul_zero,zero_mul,zero_mul,add_zero]
  rw [h.factor] at he
  apply mul_left_cancel₀ h.kp.ne'
  rwa [← mul_assoc,← mul_assoc]

theorem rise_cross :
    G L.a * ((L.u-L.a)*(L.d-L.a)) < G L.b * ((L.u-L.b)*(L.d-L.b)) := by
  have hh := h.toBody.rise h.toEdges
  have hp := h.toBody.probe h.toEdges
  have hu := sub_pos.mpr L.au
  have hv := sub_pos.mpr L.bu
  have hd := sub_pos.mpr (L.ab.trans L.bd)
  have he := sub_pos.mpr L.bd
  have hi := step_right L.ab (L.bu.trans L.uv) L.vd
  rw [← Real.log_lt_log_iff (mul_pos hp.at_a (mul_pos hu hd))
    (mul_pos hp.at_b (mul_pos hv he)),Real.log_mul hp.at_a.ne' (mul_pos hu hd).ne',
    Real.log_mul hp.at_b.ne' (mul_pos hv he).ne',Real.log_mul hu.ne' hd.ne',
    Real.log_mul hv.ne' he.ne']
  have e (x y : ℝ) : Real.log (x-y) = Real.log (y-x) := by
    rw [← neg_sub y x,Real.log_neg_eq_log]
  unfold step changeLog at hh hi
  rw [e L.u L.a,e L.d L.a,e L.u L.b,e L.d L.b]
  linarith only [hh,hi]

theorem earlier (hm : bill L ≤ mass p L.N L.n) (hd : value L < L.d * G L.d)
    (hz : Z * G Z ≤ wall L Z * discount L Z) {i j : ℝ}
    (hi : 0 < i) (hj : i < j) (hd' : j ≤ L.d) :
    G j - G i ≤ (j-i) * (1-bill L/(i*j)) := by
  have hv := (wall_value L).trans_lt hd
  have he := hz.trans_lt (wall_discount L h.dz)
  have hs : Mirror.slope G L.d Z + bill L/(L.d*Z) < 1 := by
    have h₁ := L.dp
    have h₂ := h₁.trans h.dz
    have h₃ := sub_pos.mpr h.dz
    unfold Mirror.slope
    unfold floor at he
    field_simp at he ⊢
    linarith only [he,mul_lt_mul_of_pos_right hv h₂]
  have hp := h.toBody.probe h.toEdges
  have ht := (hp.earlier hm h.nz hi hj hd').trans_lt hs
  rw [← Mirror.slope_mul G hj]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ht.le) (sub_pos.mpr hj).le

end Fifth

end
end SPR.N9.Pivot

