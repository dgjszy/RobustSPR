import SPR.N9.EndPair.Chase
import SPR.N9.TwinSlide.First

/-!
# The actual remote-root dichotomy, including a lost leading term
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

theorem remote (h : 0 < C.rem.coeff 1) :
    2*C.farPole ≤ C.W+C.p ∨ 2*C.farPole ≤ C.far+C.p := by
  have hp := C.fp₀
  rcases le_or_gt (C.W-C.farPole) (C.farPole-C.f) with hm|hm
  · right
    have h₃ := C.coeffs true 3
    change 0 ≤ C.Dₒ.coeff 3 at h₃
    rw [C.odd_gap] at h₃
    have hk := C.ξp.trans C.ξK
    have hn := hk.trans C.KN
    have fn := hp.trans C.pN
    have hw : C.f+C.W < C.μ/C.θ := (add_lt_add_left fn _).trans
      (RightPair.high hk C.ξp h₃)
    have ha := C.origin.trans C.αρ
    have hr := C.ρη.trans (C.ηξ.trans C.ξv)
    have hg := TwinSlide.first_gain C.move ha hr C.vf (hp.trans C.pq) hm
    have hB := C.Bγ.trans C.γp
    have kb := C.Kf.trans (C.fd.trans (C.dg.trans C.gB))
    exact TwinSlide.remote C.start_bounds.1 C.start_bounds.2 C.ηξ C.ξK
      C.move.pos (C.vf.trans hp) hB C.LN C.pN (C.Nδ.trans (C.δq.trans C.move.pw))
      (C.nz.trans (C.beyond h)) (by linarith only [C.vi,C.iK,hB]) hw
      (add_pos (C.xp 5 (by decide)) (hn.trans C.NW))
      hg (C.chase h) kb
  left
  linarith only [hp,hm]

end
end SPR.N9.EndPair.Chart
