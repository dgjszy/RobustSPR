import SPR.N9.Across45.Read

/-!
# Separate the two genuine prices on the central chord
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

def bot := -L.F.eval L.u / L.F₁.eval L.u
def top := L.F.eval L.v / L.E.eval L.v
def capital := (1+L.bot)*(1+L.top)

theorem red : L.F.eval L.u < 0 := L.ok.second false false L.fu L.ui
theorem black : 0 < L.F.eval L.v := Inside.val_v
theorem Epos : 0 < L.E.eval L.v := L.ok.pos false _ L.vpos
theorem blue : 0 < L.F₁.eval L.v := L.Epos.trans L.second
theorem bot_pos : 0 < L.bot := div_pos (neg_pos.mpr L.red) L.F₁_pos
theorem top_pos : 0 < L.top := div_pos L.black L.Epos
theorem top_one : 0 < 1+L.top := add_pos one_pos L.top_pos
theorem money : 0 < L.capital := mul_pos (add_pos one_pos L.bot_pos) L.top_one

theorem first_price : 1 + L.bot = L.E.eval L.u / L.F₁.eval L.u := by
  have he := L.F₁_pos
  unfold bot
  field_simp
  simp only [E,Normal.Data.W,eval_sub]
  ring

theorem last_price : 1 + L.top = L.F₁.eval L.v / L.E.eval L.v := by
  have he := L.Epos
  unfold top
  field_simp
  simp only [E,Normal.Data.W,eval_sub]
  ring

theorem capital_log :
    Real.log L.capital = growth L.u L.v L.F₁ - growth L.u L.v L.E := by
  have hu := L.ok.pos false _ L.upos
  rw [capital,L.first_price,L.last_price,
    Real.log_mul (div_pos hu L.F₁_pos).ne' (div_pos L.blue L.Epos).ne',
    Real.log_div hu.ne' L.F₁_pos.ne',Real.log_div L.blue.ne' L.Epos.ne']
  unfold growth changeLog
  ring

end
end SPR.N9.Across45.Layout
