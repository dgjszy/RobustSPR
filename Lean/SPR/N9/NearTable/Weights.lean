import SPR.N9.NearTable.One

/-!
# Two simultaneous shareAs from the last contact and the same upper envelope
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open NearTable
def mainCost := I₀ V.width V.tailRatio V.m V.n V.E
def extraCost := I₁ V.width V.tailRatio V.z V.m V.n V.E
def totalCost := V.mainCost + V.extraCost
def shareA := V.mainCost / V.totalCost
def shareB := V.shareA * V.f V.m / (V.b * V.δ)
def shareZ := V.z + (1 - V.shareA) * V.m

theorem tail_pos : 0 < V.tailRatio := V.ap.trans V.tail_high

theorem priceMain : 0 < V.mainCost := by
  have hc := V.width_pos
  have hn := V.n_pos
  have he := V.ep'
  have hw := V.tail_pos
  have hm := V.mp
  unfold mainCost I₀
  positivity

theorem priceExtra : 0 < V.extraCost := by
  have hc := V.width_pos
  have hn := V.n_pos
  have he := V.ep'
  have hw := V.tail_pos
  have hm := V.mp
  have hz := V.z_pos
  unfold extraCost I₁
  positivity

theorem total_pos : 0 < V.totalCost := add_pos V.priceMain V.priceExtra
theorem shareA_pos : 0 < V.shareA := div_pos V.priceMain V.total_pos
theorem shareA_lt : V.shareA < 1 :=
  (div_lt_one V.total_pos).mpr (lt_add_of_pos_right V.mainCost V.priceExtra)
theorem shareB_pos : 0 < V.shareB :=
  div_pos (mul_pos V.shareA_pos V.pay_pos') (mul_pos V.bp (one_pos.trans V.δ1))

theorem main_eq : V.mainCost = V.totalCost * V.shareA := (mul_div_cancel₀ _ V.total_pos.ne').symm

theorem extra_eq : V.extraCost = V.totalCost * (1 - V.shareA) := by
  rw [mul_sub,← V.main_eq,totalCost]
  ring

theorem shareB_eq : V.shareA * V.f V.m = V.shareB * V.b * V.δ := by
  rw [mul_assoc V.shareB]
  exact (div_mul_cancel₀ _ (mul_pos V.bp (one_pos.trans V.δ1)).ne').symm

theorem b_high_pos : 0 < V.atN V.m :=
  bid_pos one_pos (V.oneK.trans V.kn) V.mp V.mp.le V.n_pos

end SPR.N9.FreeRate.View
end
