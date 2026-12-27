import SPR.N9.Beam.Flow

/-!
# The two physical prices average to the same square at both orders
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem driftX :
    Jet P.drift 4 (fun t => P.L.X.eval t)
      (P.loss P.L.r * P.loss P.L.s * P.cost P.L.h * P.cost P.L.l)
      (-P.k P.L.r + -P.k P.L.s + P.r P.L.h + P.r P.L.l) := by
  have he : (fun t => P.L.X.eval t) =
      fun t => (t - P.L.r) * (t - P.L.s) * (t - P.L.h) * (t - P.L.l) := by
    funext t
    rw [Frame.X,P.L.ok.weak_eval,P.L.weak,one_mul]
    rfl
  rw [he]
  exact (((P.driftLow P.L.rv).mul (P.driftLow P.L.sv)).mul
    (P.driftLine P.L.vh.ne')).mul (P.driftLine P.vl.ne')

theorem driftC : Jet P.drift 4 (fun t => P.L.C.eval t)
    (P.loss P.L.c * P.cost P.L.d * P.cost P.L.j * P.cost P.L.z)
    (-P.k P.L.c + P.r P.L.d + P.r P.L.j + P.r P.L.z) := by
  have he : (fun t => P.L.C.eval t) =
      fun t => (t - P.L.c) * (t - P.L.d) * (t - P.L.j) * (t - P.L.z) := by
    funext t
    rw [Frame.C,P.L.ok.weak_eval,P.L.weak,one_mul]
    rfl
  rw [he]
  exact P.driftQuad P.L.cv P.L.vd P.vj P.vz

theorem driftEven : Jet P.drift 9 P.even P.ev P.eu := by
  simpa only [even,ev,eu,one_mul] using! (P.virtual.mul P.driftX).mul (P.driftWidth false)

theorem driftOdd : Jet P.drift 9 P.odd P.ov P.ou := by
  simpa only [odd,ov,ou,one_mul,neg_one_mul,zero_add] using!
    ((Jet.constant (-1)).mul (P.driftT.mul P.driftC)).mul (P.driftWidth true)

theorem weights :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ P.e ∧
      Mix (P.even P.L.v) (P.odd P.L.v) (P.up τ) P.ev P.ov (P.direction τ) P.eu P.ou := by
  obtain ⟨τ,h₁,h₂,h₃⟩ := P.flow
  exact ⟨τ,h₁,h₂,mix h₃ P.driftEven P.driftOdd P.fo P.so P.weak P.even_pos P.odd_pos⟩

end View

end
end SPR.N9.Beam

