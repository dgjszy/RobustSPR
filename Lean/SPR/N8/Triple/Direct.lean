import SPR.N8.Triple.Lower
import SPR.N8.Triple.Row0
import SPR.N8.Triple.Row1
import SPR.N8.Triple.Row2
import SPR.N8.Triple.Row3
import SPR.N8.Triple.Row4

/-!
# Coverage of all radius regimes for the first price
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

namespace Window

variable (W : Window)

theorem direct :
    0 < base W.a W.J W.M W.T W.z W.P W.Z W.R := by
  rcases W.branches with ⟨hf,hj,hm,ht⟩|⟨hf,hj,hm,ht⟩|⟨hf,ha,hz,ht⟩
  · have hm' := sub_le_iff_le_add'.mpr hm
    have hj' := sub_le_iff_le_add'.mpr hj
    have h₁ : 3/4 ≤ W.M := by linarith only [hm,W.ap]
    have h₀ := show (0:ℝ) ≤ W.M-W.O by linarith only [W.om]
    rcases lt_or_ge W.a (1/16) with ha|ha
    · exact W.lower hj' hm' (by linarith only [W.ap]) ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) (W.tiny ha h₁) le_rfl
        (by rw [hf]; exact mild0 W.ap.le ha W.z1 W.width)
    rcases lt_or_ge W.a (1/2) with hb|hb
    · exact W.lower hj' hm' (by linarith only [W.ap]) ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) h₀ (by norm_num)
        (by rw [hf]; exact mild1 ha hb W.z1 W.width)
    rcases lt_or_ge (1-W.z) (1/3) with hc|hc
    · exact W.lower hj' hm' (by linarith only [W.ap]) ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) h₀ (by norm_num)
        (by rw [hf]; exact mild2 hb W.z1 hc)
    · exact W.lower hj' W.bottom W.bottom_pos ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) h₀ (by norm_num)
        (by rw [hf]; exact mild3 hb W.zp (by linarith only [hc]))
  · have hm' := sub_le_iff_le_add'.mpr hm
    have hj' := sub_le_iff_le_add'.mpr hj
    have h₁ : 3/4 ≤ W.M := by linarith only [hm,W.ap]
    have h₀ := show (0:ℝ) ≤ W.M-W.O by linarith only [W.om]
    rcases lt_or_ge W.a (1/16) with ha|ha
    · exact W.lower hj' hm' (by linarith only [W.ap]) ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) (W.tiny ha h₁) le_rfl
        (by rw [hf]; exact sharp0 W.ap.le ha W.z1 W.width)
    rcases lt_or_ge W.a (1/2) with hb|hb
    · exact W.lower hj' hm' (by linarith only [W.ap]) ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) h₀ (by norm_num)
        (by rw [hf]; exact sharp1 ha hb W.z1 W.width)
    rcases lt_or_ge (1-W.z) (1/3) with hc|hc
    · exact W.lower hj' hm' (by linarith only [W.ap]) ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) h₀ (by norm_num)
        (by rw [hf]; exact sharp2 hb W.z1 hc)
    · exact W.lower hj' W.bottom W.bottom_pos ht (by linarith only [W.ap])
        (by linarith only [hm,W.ap]) h₀ (by norm_num)
        (by rw [hf]; exact sharp3 hb W.zp (by linarith only [hc]))
  · exact W.lower (show 1*(1+W.a)-1 ≤ W.J by linarith only [W.aj]) W.bottom W.bottom_pos
      ht (by linarith only [ha]) (by linarith only [W.pm]) (sub_nonneg.mpr W.om.le)
      (by norm_num) (by rw [hf]; exact far ha W.zp hz)

end Window

end
end SPR.N8.Triple
