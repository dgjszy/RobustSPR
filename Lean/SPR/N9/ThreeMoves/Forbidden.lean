import SPR.N9.ThreeMoves.Opening

/-!
# A single perturbation handles the three strict tests on shared windows
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def passes (g e : ℝ) : Prop :=
  (C.moved g e C.midCut).eval C.u < 0 ∧ (C.moved g e C.midCut).eval C.v < 0 ∧
    (C.moved g e C.midCut).eval C.y < 0

theorem open_pass {g : ℝ} (h : C.passes g 0) :
    ∃ e, 0 < e ∧ C.passes g e := by
  have ho (a : ℝ) : IsOpen {e | (C.moved g e C.midCut).eval a < 0} := by
    simp only [moved_read,trial_read]
    exact isOpen_lt (by fun_prop) continuous_const
  have ht : IsOpen {e | C.passes g e} := (ho _).inter ((ho _).inter (ho _))
  have hf : ∀ᶠ e in 𝓝[>] (0:ℝ), C.passes g e :=
    mem_nhdsWithin_of_mem_nhds (ht.mem_nhds h)
  exact (Eventually.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin) hf).exists

/-- K, Y and γ each separate two open windows, so signs at i, k and n drop out. -/
theorem forbidden {g : ℝ} (hg : 0 < g) : ¬ C.passes g 0 := by
  intro h
  obtain ⟨e,he,ha⟩ := C.open_pass h
  obtain ⟨G⟩ := C.moved_gate hg he
  have ht := C.mid_pos
  have hn := C.mid_le
  have hl := hn.trans_lt C.cut_η
  have hπ := C.ηξ.trans C.ξπ
  have hi := C.πb.trans (C.bs.trans (C.su.trans C.ui))
  have hx := C.ηi.trans C.iK
  have hN := C.ny.trans (C.yj.trans (C.jp.trans C.pN))
  apply Terminal.Chart.impossible
  refine ⟨C.toFrame,C.b,C.πb,C.u,C.bs.trans C.su,C.su,C.ui.trans C.iK,
    C.moved g e C.midCut,C.moved_le _ _ _,⟨C.moveBy g e C.midCut,rfl⟩,G,
    ?_,?_,?_,C.transfer_mid hg he ht hn hπ hi ?_ C.signπ,C.keep_pin C.signb ?_,ha.1,
    ?_,ha.2.1,?_,?_,?_,ha.2.2,C.keep_pin C.signp ?_,
    C.transfer_late hg he ht hn hN (C.Nδ.trans C.δO) ?_ C.signN,
    C.transfer_late hg he ht hn (hN.trans C.Nδ) C.δO ?_ C.signδ,C.keep_pin C.signq ?_⟩
  · rw [moved_read,mul_zero,mul_zero,mul_zero,zero_mul,add_zero]
    exact C.early_pair hl he he le_rfl ht (by simp [second,C.Hplus]) C.sign0
  · rw [C.move_fixed (.inl (by simp [C.shifted_read]))]
    exact C.kept C.signω (.inl (by simp [C.strip_read]))
  · rw [C.move_fixed (.inl (by simp [C.shifted_read]))]
    exact C.kept C.signα (.inl (by simp [C.strip_read]))
  · simp [second,C.Fplus]
  · rw [sheet,taylor_eval,b,sub_add_cancel]
    exact C.three.zero _ _ (by decide) (by decide)
  · rw [C.move_fixed (.inl (by simp [C.shifted_read]))]
    exact C.late_pair ht hl he he hx (C.Kv.trans (C.vy.trans C.yO))
      (by simp [second,C.Hplus]) C.signK
  · rw [C.move_fixed (.inl (by simp [C.shifted_read]))]
    exact C.late_pair ht hl he he (C.ηv.trans (C.vd.trans C.dx))
      (C.xk.trans (C.kY.trans (C.Yn.trans C.nO))) C.second_x C.signx
  · rw [C.move_fixed (.inl (by simp [C.shifted_read]))]
    exact C.kept C.signY (.inl (by simp [C.strip_read]))
  · rw [C.move_fixed (.inl (by simp [C.shifted_read]))]
    exact C.late_pair ht hl he he (C.ηv.trans C.vγ)
      (C.γn.trans C.nO) (by simp [second,C.Fplus]) C.signγ
  · rw [sheet,taylor_eval,p,sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  · simp [second,C.Hplus]
  · simp [second,C.Fplus]
  · rw [sheet,taylor_eval,q,sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)

end
end SPR.N9.Relocate.Layout
