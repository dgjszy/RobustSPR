import SPR.N9.NearTable.Actual
import SPR.N9.FreeDomain.End

/-!
# Realizing the four table coordinates if the far test fails
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open NearTable FreeTable

def tailRatio := V.width / (V.q - 1)

theorem q1 : 1 < V.q := V.δ1.trans V.δq

theorem tail_high : V.a < V.tailRatio :=
  div_lt_div_of_pos_left V.width_pos (sub_pos.mpr V.q1) (sub_lt_sub_right V.ql _)

theorem tail_low : V.tailRatio < 1 :=
  (div_lt_one (sub_pos.mpr V.q1)).mpr (sub_lt_sub_right V.δq _)

theorem actual_near (i : Test) :
    NearTable.form i V.width V.b V.m V.tailRatio =
      clean i V.width V.b V.m V.tailRatio V.z V.n V.δ
        (F V.n V.m) (B V.n V.m) (H V.n V.m) (G₀ V.n V.m) :=
  NearTable.actual i V.bz (sub_add_cancel V.n 1).symm (sub_add_cancel V.δ 1).symm

theorem cap_cost (L : V.Low) (hc : 1 ≤ V.width) :
    NearTable.form .cap V.width V.b V.m V.tailRatio < 0 := by
  have hn := V.oneK.trans V.kn
  have hf : 0 < V.f V.m := bid_pos one_pos hn V.mp V.mp.le one_pos
  have hh : ¬ V.Enough := fun h => V.far_exit L (Or.inl ⟨hc,h⟩)
  have h₁ : V.width * V.f V.m < V.b * V.δ := by
    apply lt_of_mul_lt_mul_left _ V.width_pos.le
    rw [← mul_assoc,← mul_assoc,← V.bz]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_right V.δΩ 1) V.width_pos) hf).trans (lt_of_not_ge hh)
  rw [V.actual_near,clean,at_one hn V.mp]
  have hb : 0 < B V.n V.m := bottom_pos hn V.mp V.mp.le one_pos
  apply sub_neg.mpr
  rw [mul_comm _ (bid 1 _ _ _ _),← mul_assoc]
  exact mul_lt_mul_of_pos_right h₁ hb

theorem excess_cost :
    NearTable.form .excess V.width V.b V.m V.tailRatio < 0 := by
  have h := (V.rates V.mp.le (le_max_right _ _)).1.trans (sub_lt_sub_right V.Nδ V.n)
  rw [V.actual_near,clean]
  apply sub_neg.mpr
  rw [show V.width - V.z = V.δ - V.n by unfold width z; ring]
  rw [space,mul_one,div_lt_iff₀ (den_pos one_pos V.n_pos V.mp V.mp.le)] at h
  exact h

theorem near_input (L : V.Low) : Input V.width V.b V.m V.tailRatio := by
  refine ⟨V.width_pos,mem_unit V.bp V.b1,mem_unit V.mp V.m1,
    mem_unit (V.ap.trans V.tail_high) V.tail_low,V.cap_cost L,V.excess_cost,?_,?_,?_⟩
  · intro hl hh
    by_contra! e
    exact V.far_exit L (.inr (.inl ⟨hl,hh,V.tail_high.trans e⟩))
  · intro hl hh
    by_contra! e
    exact V.far_exit L (.inr (.inr (.inl ⟨hl,hh,V.tail_high.trans e⟩)))
  · intro hl hh
    by_contra! e
    exact V.far_exit L (.inr (.inr (.inr ⟨hl,hh,V.tail_high.trans e⟩)))

end SPR.N9.FreeRate.View
end
