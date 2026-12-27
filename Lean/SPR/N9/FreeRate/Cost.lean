import SPR.N9.FreeRate.Compare

/-!
# Two finite comparisons at the high root
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {k j n K L T : ℝ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cost_width (hk : 0 < k) (hn : k < n) (hK : 0 < K)
    (hT : 0 ≤ T) (hL : K < L) :
    cost k n L T < cost k n K T := by
  have hp := hk.trans hn
  have hd := den_pos hk hp hK hT
  have hf := den_pos hk hp (hK.trans hL) hT
  have ha := sub_pos.mpr hn
  have hl := hK.trans hL
  unfold cost slope
  field_simp
  obtain ⟨z,hz,rfl⟩ := exists_pos_add_of_lt' hn
  obtain ⟨x,hx,rfl⟩ := exists_pos_add_of_lt' hL
  rw [← sub_pos]
  unfold den
  ring_nf
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cost_root (hk : K < k) (hj : k < j) (hn : j < n) (hK : 0 < K)
    (hT : 0 ≤ T) :
    cost j n K T < cost k n K T := by
  have h := hK.trans hk
  have hp := (h.trans hj).trans hn
  have hd := den_pos h hp hK hT
  have hf := den_pos (h.trans hj) hp hK hT
  have ha := sub_pos.mpr hn
  have hb := sub_pos.mpr (hj.trans hn)
  unfold cost slope
  field_simp
  obtain ⟨z,hz,rfl⟩ := exists_pos_add_of_lt' hn
  obtain ⟨x,hx,rfl⟩ := exists_pos_add_of_lt' hj
  obtain ⟨a,ha',rfl⟩ := exists_pos_add_of_lt' hk
  rw [← sub_pos]
  unfold den
  ring_nf
  positivity


end SPR.N9.FreeRate
end
