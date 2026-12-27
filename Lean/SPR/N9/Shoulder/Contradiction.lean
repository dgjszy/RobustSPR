import SPR.N9.Shoulder.Terminal
import SPR.N9.Shoulder.Payment
import SPR.N9.ShortGap.Close

/-!
# No single-end source with the three consecutive pairs and the upper mark at seven
-/

namespace SPR.N9.Shoulder

noncomputable section


open SPR.N8 SPR.N8.Stack

variable {A : Central.Data} (B : Model A)

theorem joint {a b c s : ℝ} (ha : B.frame.a ≤ a)
    (hb : B.frame.a + B.frame.b ≤ a + b) (hp : 0 < b)
    (hc : B.frame.A ≤ c) (hs : 0 < s) (hu : s ≤ B.frame.s) :
    Stack.tangent a b c s := by
  rw [B.fb] at hb
  have ht := B.th.le.trans (B.fh.symm.trans_le
    (sub_le_sub_right (one_div_le_one_div_of_le hs hu) 1))
  exact Secant.monotone (B.ap.trans_le ha) hp (B.αp.trans_le hc) B.tp hs ht
    (spread B.tp B.ap B.bp B.αp B.ba.le ha hp hb hc B.total_gt B.wins)

theorem impossible (R : Origin.Block) (p : Shift.Pin R.D 7 true) : False := by
  obtain ⟨Q,⟨T⟩,hd⟩ := witness R p
  obtain ⟨P,hm⟩ := Slice.choose Q
  let F : Model Q := ⟨P,T,hm⟩
  by_cases hh : F.area < (F.J - F.H) * F.D₀
  · exact Test.close _ (F.screen hh)
  have hs := small F hh
  exact ShortGap.impossible (F := F.frame) ⟨F.observations,hs,top F hd,deposit F,
    fun _ hl ha ↦ payment F hs hl ha,fun _ _ _ _ ha hb hp hc hu hv ↦
      joint F ha hb hp hc hu hv⟩
end
end SPR.N9.Shoulder

