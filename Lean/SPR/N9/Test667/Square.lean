import SPR.N9.Test667.Odd

/-!
# The square and range tests
-/
namespace SPR.N9.Test667.Fits
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}
variable (h : Fits D c)
include h

theorem base : Lo c.base D.basic :=
  ((h.L.add h.b).mul (Lo.compl h.I D.su.le)).add ((h.L.mul h.b).mul h.i)

theorem left : Lo c.left
    (4*D.A*D.B*D.A*(D.d+D.n*D.s)*(1-D.s+D.n*D.U/D.Y)) := by
  have hh := h.L.times 4
  norm_num only [Nat.cast_ofNat] at hh
  exact (((hh.mul h.b).mul h.L).mul (h.t.add (h.m.mul h.i))).mul
    ((Lo.compl h.I D.su.le).add ((h.m.mul h.e).div h.Y D.Yp))

theorem square_bound : c.left < high (c.E-c.base) (c.E-c.base) := by
  have hh := h.E.sub h.base D.cash₂p.le
  exact h.left.lt (hh.mul hh) (by rw [← pow_two]; exact D.square_norm)

theorem range : c.b+c.e < 2*unit := by
  apply (h.b.add h.e).lt (Hi.one.times 2)
  norm_num
  exact D.capB

theorem L_lt : max c.level c.gain < c.A :=
  max_lt (vlt.mp (h.level.trans_le h.A.le)) (vlt.mp (h.gain.trans_le h.A.le))

end
end SPR.N9.Test667.Fits
