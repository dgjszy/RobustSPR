import SPR.N9.Revisit.Signs

/-!
# The same sixteen windows for the free positive affine factor
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem free_obstruction {t g e : ℝ} (ht : 0 < t) (he : t < C.η) (hg : 0 < g)
    (hp : 0 < e) (ha : C.acceptable t g e) (G : C.entry t g e) : False := by
  have hπ := C.ηξ.trans C.ξπ
  have hu := C.πb.trans (C.bs.trans C.su)
  have hv := C.ηi.trans C.iK
  have hN := C.yj.trans (C.jp.trans C.pN)
  have ho := C.Nδ.trans C.δO
  apply Terminal.Chart.impossible
  refine ⟨C.toFrame,C.b,C.πb,C.u,C.bs.trans C.su,C.su,C.ui.trans C.iK,
    C.trial t g e,C.trial_degree t g e,⟨C.adjust t g e,rfl⟩,G,
    C.early_pair he hg hp le_rfl ht ?_ C.sign0,
    C.kept C.signω (.inl ?_),C.kept C.signα (.inl ?_),
    C.late_pair ht he hg hp hπ (hu.trans (C.uv.trans (C.vy.trans C.yO))) ?_ C.signπ,
    C.kept C.signb (.inr ?_),ha.1,
    C.late_pair ht he hg hp hv (C.Kv.trans (C.vy.trans C.yO)) ?_ C.signK,ha.2.1,
    C.late_pair ht he hg hp (C.ηv.trans (C.vd.trans C.dx))
      (C.xk.trans (C.kY.trans (C.Yn.trans C.nO))) C.second_x C.signx,
    C.kept C.signY (.inl ?_),
    C.late_pair ht he hg hp (C.ηv.trans C.vγ) (C.γn.trans C.nO) ?_ C.signγ,
    ha.2.2,C.kept C.signp (.inr ?_),
    C.late_pair ht he hg hp ((C.ηv.trans C.vy).trans hN) ho ?_ C.signN,
    C.late_pair ht he hg hp ((C.ηv.trans C.vy).trans (hN.trans C.Nδ)) C.δO ?_ C.signδ,
    C.kept C.signq (.inr ?_)⟩
  · simp [second,C.Hplus]
  · simp [C.strip_read]
  · simp [C.strip_read]
  · simp [second,C.Fplus]
  · rw [sheet,taylor_eval,b,sub_add_cancel]
    exact C.three.zero _ _ (by decide) (by decide)
  · simp [second,C.Hplus]
  · simp [C.strip_read]
  · simp [second,C.Fplus]
  · rw [sheet,taylor_eval,p,sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  · simp [second,C.Hplus]
  · simp [second,C.Fplus]
  · rw [sheet,taylor_eval,q,sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)

end Layout

end
end SPR.N9.Relocate
