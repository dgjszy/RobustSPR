import SPR.N9.Pair115.Separate

/-!
# A four-term bound when the terminal pair is on the same sheet
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Budget115

def levy (p q : ℝ) := price D.r D.s D.m D.β + price D.r D.s D.m D.ν +
  price D.r D.s p D.j + price D.r D.s q D.d

def reduce (p q t : ℝ) := D.lastPart t/(p-t)/(q-t)

theorem levy_bill {p q : ℝ} (hn : D.ν < D.m) (hp : D.j < p) (hq : p < q) :
    Bill D.r D.s (D.reduce p q) (D.levy p q) := by
  have h₁ := Bill.down D.rs' D.sβ' (D.βh.trans D.hm)
  have h₂ := Bill.down D.rs' D.snu hn
  have h₃ := Bill.down D.rs' D.sj' hp
  have h₄ := Bill.down D.rs' D.sd
    (D.dx.trans (D.xβ.trans (D.βh.trans (D.hm.trans (D.mj.trans (hp.trans hq))))))
  have he := ((h₁.mul h₂).mul h₃).mul h₄
  unfold levy
  convert he using 2
  unfold reduce lastPart
  ring

namespace Live
variable {D} (h : D.Live)
include h

theorem gain_step {p q : ℝ} (hn : D.ν < D.m) (hp : D.j < p) (hq : p < q)
    (hc : D.L.val D.r/(p-D.r)/(q-D.r) < D.L.val D.s/(p-D.s)/(q-D.s)) :
    (1+(D.s-D.r)*D.levy p q)*D.firstPart D.r < D.firstPart D.s := by
  have hb := D.levy_bill hn hp hq
  rw [h.read_r,h.read_s] at hc
  simp only [mul_div_assoc,mul_assoc] at hc
  have he : D.firstPart D.r*D.reduce p q D.r < D.firstPart D.s*D.reduce p q D.s :=
    (mul_lt_mul_iff_right₀ D.pp).mp hc
  apply lt_of_mul_lt_mul_right _ hb.last.le
  convert (mul_le_mul_of_nonneg_left hb.compare D.r_positive.le).trans_lt he using 1
  ac_rfl
end Live

end
end SPR.N9.Twelve.Frame
