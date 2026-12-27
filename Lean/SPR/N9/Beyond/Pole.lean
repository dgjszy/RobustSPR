import SPR.N9.Beyond.Parabola
import SPR.N9.Beyond.Width

/-!
# The extrapolated quadratic and the very same true width at d

At d the weak odd term drops out, but the even term is positive.
No estimate assumes i to be on either side of the second weak root.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

theorem dt_read (hs : C.row = 6) (L : Twin.Pair) {N : Twin.Pair} (hn : C.Fact N) :
    let k := (C.capture hs L).shiftedLead
    (C.d - C.τ)^2 * C.span C.d ^ 2 * (k * N.val C.d) =
      (C.d - C.r) * (C.d - C.s) * (C.d - C.i) * C.lateChunk C.d k := by
  have he := C.actual hn C.d
  have hz : C.fiveLayout.T C.d = 0 := by
    change C.d * ((C.c-C.d)*(C.d-C.d)*(C.j-C.d)) = 0
    simp
  rw [hz,zero_mul,add_zero] at he
  change ((C.d-C.x)*(C.d-C.y))^2*((C.d-C.τ)^2*N.val C.d) =
    (C.r-C.d)*(C.s-C.d)*(C.h-C.d)*(C.l-C.d)*
      ((C.α-C.d)*(C.i-C.d)*(C.k-C.d)*(C.n-C.d)) at he
  rw [show (C.d-C.x)*(C.d-C.y) = C.span C.d by unfold span; ring,
    show (C.r-C.d)*(C.s-C.d) = (C.d-C.r)*(C.d-C.s) by ring,
    show (C.α-C.d)*(C.i-C.d) = (C.d-C.α)*(C.d-C.i) by ring] at he
  dsimp only
  unfold lateChunk
  convert congrArg (fun t => (C.capture hs L).shiftedLead * t) he using 1 <;> ac_rfl

theorem pole_cost (hs : C.row = 6) (L : Twin.Pair) {N : Twin.Pair} (hn : C.Fact N) :
    let k := (C.capture hs L).shiftedLead
    (C.d - C.r) * (C.d - C.s) * (C.d - C.i) * (C.δ - C.d)^2 <
      (C.d - C.τ) * C.span C.d * (k * N.val C.d) := by
  have hd := C.τc.trans C.cd
  have hv : 0 < C.span C.d := mul_pos (sub_pos.mpr C.dx) (sub_pos.mpr (C.dx.trans C.xy))
  have hh := mul_pos (mul_pos (sub_pos.mpr (C.rs.trans C.sd)) (sub_pos.mpr C.sd))
    (sub_pos.mpr (C.iu.trans (C.uv.trans C.vd)))
  have he := mul_lt_mul_of_pos_left (C.chunk_high hs L hd C.dx) hh
  rw [← C.dt_read hs L hn] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos (sub_pos.mpr hd) hv).le
  dsimp only
  rw [sq,sq (C.d - C.τ),sq (C.span C.d)] at he
  rw [sq]
  convert he using 1 <;> simp only [mul_assoc, mul_left_comm, mul_comm]

/-- The pole test no longer involves either coefficient of the lower residual. -/
theorem pole_limit (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    (C.s - C.r) * ((C.d - C.r) * (C.d - C.s) * (C.d - C.i) * (C.δ - C.d)^2) <
      (C.d - C.τ) * C.span C.d * C.beyondPrice hs L C.d := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  have hv : 0 < C.span C.d := mul_pos (sub_pos.mpr C.dx) (sub_pos.mpr (C.dx.trans C.xy))
  have ht := mul_pos (sub_pos.mpr (C.τc.trans C.cd)) hv
  refine (mul_lt_mul_of_pos_left (C.pole_cost hs L hn) (sub_pos.mpr C.rs)).trans ?_
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left (C.beyond hs h hn C.sd.le) ht

end
end SPR.N9.Pole44.Chart
