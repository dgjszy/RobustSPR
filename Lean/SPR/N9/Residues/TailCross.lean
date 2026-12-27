import SPR.N9.Residues.TailPair

/-!
# A shifted product comparison, also when the last root touches the last node
-/
namespace SPR.N9.Residues
noncomputable section

variable {a b t u z o q : ℝ}

theorem edge_gain (ha : 0 < a) (hab : a < b) (ht : b < t) (hu : t < u) :
    edge a b u / edge a b t - 1 =
      (b - a) * (1 / t - 1 / u) / (edge 0 a u * edge 0 b t) := by
  have hb := ha.trans hab
  have := hb.trans ht
  have := (hb.trans ht).trans hu
  have := sub_pos.mpr ht
  have := sub_pos.mpr (hab.trans ht)
  have := sub_pos.mpr ((hab.trans ht).trans hu)
  unfold edge
  simp only [sub_zero]
  field_simp
  ring

theorem tail_cross (ha : 0 < a) (hab : a < b) (hz : b < z) (ht : z < t)
    (hq : t < q) (ho : b < o) (h : q < o → 1 / q - 1 / o < 1 / z - 1 / t) :
    edge a b z * edge a b o < edge a b q * edge a b t := by
  rcases le_or_gt o q with he|he
  · have k : edge a b o ≤ edge a b q := by
      rcases he.eq_or_lt with rfl|hh
      · exact le_rfl
      exact (edge_mono hab ho hh).le
    rw [mul_comm (edge a b q)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (edge_mono hab hz ht) k
      (edge_pos hab hz).le (edge_pos hab (hz.trans (ht.trans hq)))
  have hb := ha.trans hab
  have hq' := hz.trans (ht.trans hq)
  have hm := mul_le_mul (edge_mono ha (hab.trans (hz.trans ht)) (hq.trans he)).le
    (edge_mono hb hz (ht.trans hq)).le (edge_pos hb hz).le (edge_pos ha (hab.trans ho)).le
  have hd := mul_pos (edge_pos ha (hab.trans (hz.trans ht))) (edge_pos hb hz)
  have hp := mul_pos (sub_pos.mpr hab)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (hb.trans hq') he))
  have hh := (div_le_div_of_nonneg_left hp.le hd hm).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (h he) (sub_pos.mpr hab)) hd)
  rw [← edge_gain ha hab hq' he,← edge_gain ha hab hz ht,sub_lt_sub_iff_right] at hh
  rw [div_lt_div_iff₀ (edge_pos hab hq') (edge_pos hab hz)] at hh
  simpa only [mul_comm] using hh

end
end SPR.N9.Residues
