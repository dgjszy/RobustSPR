import SPR.N9.Narrow.Conversion
import SPR.N9.Narrow.Original

/-!
# Both components must be nonnegative for the original data
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


theorem all_corners {s k j : ℕ} (P : Triple) (h : eligible s k j) (hb : S.bundle j P) :
    0 ≤ S.assess (S.layer s k * P) := by
  have hj : 0 < j ∧ 2 ≤ k + j := by unfold eligible at h; omega
  apply S.corner s k j (k + j - 2) P hb hj.1 (by omega)
  intro X hx
  have hc := S.cert h hx
  rw [S.clear_price] at hc
  exact nonneg_of_mul_nonneg_right hc (mul_pos (mul_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) S.Bp) S.mod_pos) S.pad_pos)
    (pow_pos (S.u₀p s) _)) S.scale_pos)

theorem tail_range : ∀ x ∈ S.tailList, S.inRange x := by
  intro x hx
  simp only [tailList,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨S.Zp.le,S.ZV.le⟩
  · exact ⟨S.Np.le,S.NV.le⟩
  exact ⟨S.Rp.le,S.RV.le⟩

theorem low_valid : 0 ≤ S.assess S.lowPrice := by
  unfold lowPrice
  apply S.end_rows
  · intro x hx
    rcases List.mem_cons.mp hx with h|h
    · exact h.symm ▸ (show S.inRange S.K from ⟨S.Kp.le,S.KV.le⟩)
    exact S.tail_range _ h
  intro k hk hk'
  apply S.pair_test _ S.Lp.le S.LJ.le S.JV.le
  intro v hv hv'
  exact S.all_corners _ (Or.inr ⟨rfl,rfl,hk,hk'⟩) (S.solo ⟨hv,hv'⟩)

theorem high_valid : 0 ≤ S.assess S.highPrice := by
  unfold highPrice
  apply S.end_rows _ _ _ _ S.tail_range
  intro k hk hk'
  apply S.three_pairs
  intro v w x hv hw hx
  rw [mul_assoc,mul_assoc,← mul_assoc (S.pairedAt v)]
  exact S.all_corners _ (Or.inl ⟨rfl,rfl,hk,hk'⟩) (S.join (S.join (S.solo hv) hw) hx)

/-- The positive-gain side cannot include a physical region-2 mark. -/
theorem impossible (S : Site) : False :=
  S.original_neg.not_ge (add_nonneg (mul_nonneg S.mp.le S.low_valid)
    (mul_nonneg (sub_pos.mpr S.m1).le S.high_valid))

end Site

end
end SPR.N9.Billing

