import SPR.N9.Relocate.Recover

/-!
# All pins are read on the same perturbation
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem old_z : 0 < C.base.eval C.z := by
  rw [base,taylor_eval,z,sub_add_cancel]
  exact contact C.ok C.one

theorem pin_a (g : ℝ) : 0 < (C.probe g).eval C.a := by
  have h : 0 < C.base.eval C.a := by
    rw [base,taylor_eval,a,sub_add_cancel]
    exact contact C.ok C.threeL
  have he : (C.sheet false true).eval C.a = 0 := by
    rw [sheet,taylor_eval,a,sub_add_cancel]
    exact C.threeL.zero _ _ (by decide) (by decide)
  rw [C.read,he,mul_zero,sub_zero]
  exact h

def gateType (g : ℝ) := Gateway (C.probe g) true C.α (min C.r C.ρ) (max C.r C.ρ) C.ξ

/-- The late comparison needs no information on the earlier of z and ρ. -/
theorem obstruction {t : ℝ} (D : Cut C.η C.O C.v C.y t) (ht : 0 < t)
    (he : t < C.η) (G : C.gateType D.g) : False := by
  have hη := C.zpos.trans C.zη
  have hh := C.αρ.trans C.ρη
  have hi := C.su.trans C.ui
  have hv := C.su.trans C.uv
  have hπ := C.πb.trans C.bs
  have hx := C.ξπ.trans hπ
  apply Terminal.Chart.impossible
  refine ⟨C.toFrame,C.b,C.πb,C.u,C.bs.trans C.su,C.su,C.ui.trans C.iK,
    C.probe D.g,C.degree D.g,⟨C.changeBy D.g,rfl⟩,G,
    C.below D ht he le_rfl ht ?_ C.sign0,
    C.hold C.signω (.inl ?_),C.hold C.signα (.inl ?_),
    C.earlier (hη.trans (C.ηξ.trans C.ξπ)) (hπ.trans hv) D.gp
      (C.plus _ (hh.trans (C.ηξ.trans C.ξπ)) (hπ.trans hi)) C.signπ,
    C.hold C.signb (.inr (.inr (.inr ?_))),
    C.earlier (hη.trans C.ηu) C.uv D.gp (C.plus _ (hh.trans C.ηu) C.ui) C.signu,
    C.raiseK D.gp,C.hold C.signv (.inr (.inl rfl)),
    C.above D ht he (C.ηv.trans (C.vd.trans C.dx))
      (C.xk.trans (C.kY.trans (C.Yn.trans C.nO))) C.second_x C.signx,
    C.hold C.signY (.inl ?_),
    C.above D ht he (C.ηv.trans C.vγ) (C.γn.trans C.nO) ?_ C.signγ,
    C.hold C.signy (.inr (.inr (.inl rfl))),
    C.hold C.signp (.inr (.inr (.inr ?_))),
    C.later (C.yj.trans (C.jp.trans C.pN)) D.gp C.signN,
    C.later (C.yj.trans (C.jp.trans (C.pN.trans C.Nδ))) D.gp C.signδ,
    C.hold C.signq (.inr (.inr (.inr ?_)))⟩
  · rw [second,C.Hplus]; ring
  · simp [C.strip_read]
  · simp [C.strip_read]
  · rw [sheet,taylor_eval,b,sub_add_cancel]
    exact C.three.zero _ _ (by decide) (by decide)
  · simp [C.strip_read]
  · rw [second,C.Fplus]; ring
  · rw [sheet,taylor_eval,p,sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  · rw [sheet,taylor_eval,q,sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)

end Layout

end
end SPR.N9.Relocate
