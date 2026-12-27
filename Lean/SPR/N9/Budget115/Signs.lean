import SPR.N9.Budget115.Base

/-!
# Four placements of a ratio, including the two first roots
-/
namespace SPR.N9.Budget115
noncomputable section

open SPR.N8 Chord12
variable {a b : ℝ} {f g : ℝ → ℝ} {r s : ℝ}

theorem Bill.inside {u v : ℝ} (hu : a < u) (hv : u < v) (hb : v < b) :
    Bill a b (ratio u v) (price a b u v) :=
  ⟨hu.trans (hv.trans hb), (div_pos (sub_pos.mpr hv)
      (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hb))).le,
    div_pos (sub_pos.mpr hb) (sub_pos.mpr (hv.trans hb)),
    (paid hu.ne' hb.ne (hv.trans hb).ne).le⟩

theorem Bill.right {u v : ℝ} (ha : a < b) (hv : b < v) (hu : v < u) :
    Bill a b (ratio u v) (price a b u v) :=
  ⟨ha,(div_pos_of_neg_of_neg (sub_neg.mpr hu) (mul_neg_of_pos_of_neg
      (sub_pos.mpr (ha.trans (hv.trans hu))) (sub_neg.mpr hv))).le,
    div_pos_of_neg_of_neg (sub_neg.mpr hv) (sub_neg.mpr (hv.trans hu)),
    (paid (ha.trans (hv.trans hu)).ne' hv.ne' (hv.trans hu).ne').le⟩

theorem Bill.past {u : ℝ} (ha : a < b) (hp : 0 < u) (hu : u < a) :
    Bill a b (Chord12.first u) (price a b u 0) := by
  have hb := hu.trans ha
  have hn := hp.trans hb
  refine ⟨ha,(div_pos_of_neg_of_neg (sub_neg.mpr hp)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hu) (sub_pos.mpr hn))).le,
    div_pos hn (sub_pos.mpr hb),?_⟩
  simpa only [ratio,Chord12.first,sub_zero] using (paid hu.ne hn.ne hb.ne).le

theorem Bill.down {u v : ℝ} (ha : a < b) (hv : b < v) (hu : v < u) :
    Bill a b (fun t => (v-t)/(u-t)) (price a b u v) := by
  rw [show (fun t => (v-t)/(u-t)) = ratio u v by
    ext t; rw [ratio,← neg_sub t v,← neg_sub t u,neg_div_neg_eq]]
  exact Bill.right ha hv hu

end
end SPR.N9.Budget115
