import SPR.N8.Upper566.Strict
import SPR.N8.Corridor566.Order

/-!
# Distances used by all three physical windows
-/

namespace SPR.N8.Upper566

noncomputable section

namespace Reading

variable (R : Reading)

def unit := R.w - R.τ

theorem unit_pos : 0 < R.unit :=
  sub_pos.mpr (R.head.trans (R.ra.trans (R.ab.trans (R.bc.trans R.cw))))

def at' (t : ℝ) := (t - R.τ) / R.unit

theorem mono : StrictMono R.at' :=
  fun _ _ ht => (div_lt_div_iff_of_pos_right R.unit_pos).mpr (sub_lt_sub_right ht _)

theorem before (t : ℝ) : 0 < R.at' t ↔ R.τ < t := by
  rw [at', lt_div_iff₀ R.unit_pos, zero_mul, sub_pos]

theorem beforeOne (t : ℝ) : R.at' t < 1 ↔ t < R.w := by
  rw [at', div_lt_one R.unit_pos, unit, sub_lt_sub_iff_right]

theorem after (t : ℝ) : 1 < R.at' t ↔ R.w < t := by
  rw [at', one_lt_div R.unit_pos, unit, sub_lt_sub_iff_right]

namespace Valid

variable {R : Reading} (V : R.Valid)

include V

/-- β and N on the witness are k and n in the unit coordinates. -/
def order : Corridor566.Order :=
  ⟨R.τ/R.unit, (R.τ-R.α)/R.unit, R.at' R.r, R.at' R.a, R.at' R.ρ,
    R.at' R.η, R.at' R.b, R.at' R.c, R.at' R.ξ, R.at' R.f,
    R.at' R.i, R.at' R.A, R.at' R.v, R.at' R.d, R.at' R.x,
    R.at' R.β, R.at' R.k, R.at' R.γ, R.at' R.N, R.at' R.z,
    R.at' R.j, R.at' R.p, R.at' R.B, R.at' R.δ, R.at' R.q,
    R.at' R.l, R.at' R.s, R.at' R.h, R.at' R.n,
    div_pos (sub_pos.mpr R.first) R.unit_pos,
    (div_lt_div_iff_of_pos_right R.unit_pos).mpr (sub_lt_self _ R.pos),
    (R.before _).mpr R.head, R.mono R.ra, R.mono R.ar,
    R.mono R.re, R.mono R.eb, R.mono R.bc,
    (R.beforeOne _).mpr R.cw, (R.after _).mpr R.wi, R.mono R.ifr,
    R.mono R.fi, R.mono R.iA, R.mono R.Av,
    R.mono R.vd, R.mono R.dx, R.mono R.xb,
    R.mono R.bk, R.mono R.kg, R.mono R.gn,
    R.mono R.nz, R.mono R.zj, R.mono R.jp,
    R.mono R.pB, R.mono R.Bd, R.mono R.dq,
    R.mono R.ql, (R.after _).mpr R.ws, R.mono R.sv,
    R.mono V.third.1, R.mono V.third.2, R.mono.le_iff_le.mpr R.is,
    R.mono.le_iff_le.mpr V.second, R.mono R.dn⟩

end Valid
end Reading

end
end SPR.N8.Upper566
