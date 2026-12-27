import SPR.N9.Packet.Upper
import SPR.N9.Packet.Logs
import SPR.N8.Twin.Fields

/-!
# Transport of the last even gap at the first odd anchor
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio SPR.N8

noncomputable section

variable (L : Layout 3)


def f := L.Q.coeff 8 / L.X₀.coeff 4
def δ := L.c + L.F.coeff 4 * (L.ζ - L.c) / L.f

theorem fp : 0 < L.f := div_pos L.octic L.valid.lead

theorem led : L.Q.coeff 8 = L.X₀.coeff 4 * L.f :=
  (mul_div_cancel₀ _ L.valid.lead.ne').symm

theorem reduce : L.f < L.F.coeff 4 := by
  rw [f,div_lt_iff₀ L.valid.lead,mul_comm,L.high_eq]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos L.neg (L.valid.top _ _))

theorem at_anchor : L.f * (L.δ - L.c) = L.F.coeff 4 * (L.ζ - L.c) := by
  rw [δ,add_sub_cancel_left,mul_div_cancel₀ _ L.fp.ne']

theorem farther : L.ζ < L.δ := by
  apply lt_of_mul_lt_mul_left _ L.fp.le
  linarith only [L.at_anchor,mul_lt_mul_of_pos_right L.reduce (sub_pos.mpr L.cζ)]

def shape : Twin.Layout :=
  ⟨L.a,L.b,L.u,L.v,L.x,L.y,L.r,L.c,L.s,L.d,L.h,L.j,L.l,L.α,L.β,L.γ,L.δ,L.i,L.k,L.n,L.k₀,
    L.rp,L.ra,L.aα,L.αb,L.bc,L.cu,L.ui,L.iβ,L.βv,L.vs,L.sx,L.xk,L.ky,L.yd,L.dh,
    L.valid.mono 5 6 (by decide) (by decide) (by decide),L.jl,L.dγ,L.γj.le,
    (L.jζ.trans L.farther).le,L.kk₀,L.k₀h.le,L.k₀γ,L.γn,L.nl.le,L.nζ.trans L.farther⟩

theorem upper_chord : Twin.Upper L.Q L.x L.y L.u L.v L.γ L.j L.n := by
  have hu := L.uv.trans L.vx
  have hn := L.yγ.trans L.γn
  have hj := L.yγ.trans L.γj
  dsimp only [Twin.Upper]
  rw [ratio_exp (L.three_pos L.late) (L.three_pos L.last),
    gain_exp L.late.pos L.last.pos,chord_exp hu.ne' (hu.trans L.xy).ne',
    chord_exp L.vx.ne' (L.vx.trans L.xy).ne',chord_exp (L.xy.trans hj).ne hj.ne,
    chord_exp (L.xy.trans L.yγ).ne L.yγ.ne,chord_exp (L.xy.trans hn).ne hn.ne]
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_lt_exp]
  push_cast
  linarith only [L.late_sharp]

theorem initial : ∃ I : Twin.Initial L.Q, I.toLayout = L.shape := by
  obtain ⟨p,h⟩ := L.extract
  have hx := L.three_pos L.late
  have ha := L.one_pos L.low
  have hb := L.one_pos L.high
  have hi := Twin.first_grows h.split L.rp L.ra L.ab L.bu L.uv L.vγ L.γj.le ha L.lower
  have hj := Twin.last_falls h.split L.m₁.pos L.uv L.vx L.xy L.yγ L.γj.le L.γn hx L.upper_chord
  obtain ⟨A,B,hA,hf⟩ := Twin.choose L.low.pos L.ab (L.bc.trans L.cx) L.xy L.octic
    h.no_paid ha hb h.split.ray h.sheet.degree h.lead_eq h.split.factor hi hj
  exact ⟨⟨L.shape,A,B,hA,L.octic,hf,L.lower,L.upper_chord,ha,hb,hx,L.small⟩,rfl⟩

end
end SPR.N9.Short.Layout

