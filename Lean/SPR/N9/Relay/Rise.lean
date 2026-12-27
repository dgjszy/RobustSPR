import SPR.N9.Relay.Charges

/-!
# Four substitutions in increasing index order
-/

namespace SPR.N9.Relay

noncomputable section

namespace Positions

variable (T : Positions)

theorem rise : Rise T.H T.early T.late T.earlySum T.lateSum T.earlyProd T.lateProd := by
  have h0 : Rise T.H (V T.a T.b T.w T.y) (V T.u T.b T.w T.y)
      (S T.a T.b T.w T.y) (S T.u T.b T.w T.y) (W T.a T.b T.w T.y) (W T.u T.b T.w T.y) := by
    have ht := step T.ap T.au T.u1 (mul_pos (mul_pos T.b0 T.w0) T.y0)
      (mul_pos (mul_pos T.pos_b T.pos_w) T.pos_y) T.one (T.b+T.w+T.y)
    unfold V S W
    convert ht using 1 <;> ring
  have h1 : Rise T.H (V T.u T.b T.w T.y) (V T.u T.v T.w T.y)
      (S T.u T.b T.w T.y) (S T.u T.v T.w T.y) (W T.u T.b T.w T.y) (W T.u T.v T.w T.y) := by
    have ht := step T.pos_b T.bv T.v1 (mul_pos (mul_pos T.u0 T.w0) T.y0)
      (mul_pos (mul_pos T.pos_u T.pos_w) T.pos_y) T.two (T.u+T.w+T.y)
    unfold V S W
    convert ht using 1 <;> ring
  have h2 : Rise T.H (V T.u T.v T.w T.y) (V T.u T.v T.p T.y)
      (S T.u T.v T.w T.y) (S T.u T.v T.p T.y) (W T.u T.v T.w T.y) (W T.u T.v T.p T.y) := by
    have ht := step T.pos_w T.wp T.p1 (mul_pos (mul_pos T.u0 T.v0) T.y0)
      (mul_pos (mul_pos T.pos_u T.pos_v) T.pos_y) T.three (T.u+T.v+T.y)
    unfold V S W
    convert ht using 1 <;> ring
  have h3 : Rise T.H (V T.u T.v T.p T.y) (V T.u T.v T.p T.q)
      (S T.u T.v T.p T.y) (S T.u T.v T.p T.q) (W T.u T.v T.p T.y) (W T.u T.v T.p T.q) := by
    have ht := step T.pos_y T.yq T.q1 (mul_pos (mul_pos T.u0 T.v0) T.p0)
      (mul_pos (mul_pos T.pos_u T.pos_v) T.pos_p) T.four (T.u+T.v+T.p)
    unfold V S W
    convert ht using 1 <;> ring
  exact h0.trans (h1.trans (h2.trans h3))

end Positions

end
end SPR.N9.Relay

