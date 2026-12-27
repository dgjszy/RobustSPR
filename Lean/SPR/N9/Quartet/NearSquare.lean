import SPR.N9.Quartet.NearInput

/-!
# Read the integer comparison on both sides of the loss threshold
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem semi (hm : M.m < 2) (hx : M.G < M.m ∨ 2 / 7 ≤ M.m) :
    0 ≤ Seal.near M.m M.G M.Y := by
  rcases lt_or_ge M.G M.m with h|h
  · exact Seal.low M.mp hm M.Gp M.Yp h
  exact Seal.high (hx.resolve_left (not_lt.mpr h)) hm M.Yp h

theorem near_square (hm : M.m < 2) (hx : M.G < M.m ∨ 2 / 7 ≤ M.m) :
    M.line ^ 2 ≤ 8 * M.total := by
  have he := M.semi hm hx
  have hq : M.G + M.Y = M.Q := by unfold Q G Y; ring
  have hl : M.G + 2 * M.Y = M.l := by unfold l G Y; rw [M.eq]; ring
  have hb : M.p + M.l = M.B := rfl
  simp only [Seal.near,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,←M.step,hq,hl,hb] at he
  refine M.lower_square (M.H₀_bound hm) M.J₀_bound ?_
  rw [M.unit_map.1,M.unit_map.2]
  have hp := M.pp
  have hw := M.Bp
  have hu := M.mp
  have hv := M.Qp
  unfold z H₀ J₀
  field_simp
  linarith only [he]

end Model
end
end SPR.N9.Quartet

