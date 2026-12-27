import SPR.N8.Projection566.Chord
import SPR.N8.Corridor566.SwitchBound

/-!
# The upper bound on the late reciprocal gap
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem gap_pos : 0 < P.gap := div_pos (sub_pos.mpr (P.NX.trans P.XD))
  (mul_pos (sub_pos.mpr P.gD) (sub_pos.mpr P.N1))

theorem gap_eq :
    P.src.down P.src.n/P.src.down P.src.d = 1+P.o*P.gap := by
  have hd := P.src.dp
  have hn := P.src.np
  have hs := sub_pos.mpr P.src.sd
  have hw := sub_pos.mpr P.src.wd
  have hv := sub_pos.mpr P.src.wn
  unfold Scene.down gap N D o g
  rw [show 1-P.src.s*(1/P.src.d) = (P.src.d-P.src.s)/P.src.d by field_simp,
    show 1-1/P.src.n = (P.src.n-1)/P.src.n by field_simp]
  field_simp
  ring

theorem small : P.o*P.gap < 1 := by
  have h := P.valid.two_n
  rw [P.gap_eq] at h
  linarith only [h]

theorem bound :
    P.src.down P.src.n/P.src.down P.src.d <
      P.g*P.src.up P.src.c/(P.src.up P.src.a^2*P.src.up P.src.η) := by
  let D := P.src
  have he := D.up_pos D.ηw
  have ha := D.up_pos D.aw
  have hb := D.up_pos D.bw
  have hd := D.down_pos D.sd
  have hn := D.down_pos (D.sx.trans D.xn)
  have hs := D.up_inc D.ηb D.bw
  have hl := D.down_inc (D.sx.trans D.xn) D.nm
  have h : D.up D.a^2 * D.up D.η^2 * D.down D.n <
      D.s * D.up D.c * D.up D.η * D.down D.d :=
    lt_trans (by gcongr) P.valid.bound
  change D.down D.n/D.down D.d < D.s*D.up D.c/(D.up D.a^2*D.up D.η)
  field_simp at h ⊢
  exact h

theorem beta_eq :
    P.g*P.src.up P.src.c/(P.src.up P.src.a^2 * P.src.up P.src.η) = 1+P.o*P.β := by
  have he := P.εp
  have hc := sub_pos.mpr (P.ae.trans (P.eb.trans P.bc))
  have ha := sub_pos.mpr P.a1
  have hh := sub_pos.mpr (P.a1.trans P.g1)
  have hb := sub_pos.mpr (P.e1.trans P.g1)
  have hw := sub_pos.mpr P.c1
  change P.g*((P.g-P.c)/(1-P.c))/(((P.g-P.a)/(1-P.a))^2*((P.g-P.e)/P.ε)) = _
  have hu : 1+P.u = (P.g-P.a)/(1-P.a) := by rw [u, o]; field_simp; ring
  rw [β, hu, σ, o]
  field_simp
  unfold ε
  ring

theorem cap : P.gap < P.β := by
  have h := P.bound
  rw [P.gap_eq, P.beta_eq] at h
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h) P.op.le

end Profile

end
end SPR.N8.Projection566
