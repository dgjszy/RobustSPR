import SPR.N9.Residues.Inside
import SPR.N9.Residues.TailPair

/-!
# The actual quartic width tested at the upper third root and the last contact
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem Nq : L.N < L.q := L.Nδ.trans L.δq
theorem Np : 0 < L.N := L.ok.zpos true true 2

theorem tail_width :
    L.q⁻¹ ^ 4 * (-L.H.eval L.q) < L.N⁻¹ ^ 4 * (-L.H.eval L.N) := by
  have hd : L.W.natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (L.ok.edge true true) (L.ok.edge true false))
  have h := L.ok.flip.width_mono false (inv_pos.mpr L.qp)
    (inv_anti₀ L.Np L.Nq.le)
  rw [Data.flip_width,show (!false) = true by rfl,
    Windows.Data.inv_eval hd (inv_pos.mpr L.qp), Windows.Data.inv_eval hd (inv_pos.mpr L.Np),
    inv_inv,inv_inv] at h
  have hv : L.H₁.eval L.N = 0 := L.ok.root true true 2
  have hp : 0 < L.H₁.eval L.q := L.last true true L.W₄q
  change L.q⁻¹ ^ 4 * L.W.eval L.q ≤ L.N⁻¹ ^ 4 * L.W.eval L.N at h
  unfold W Data.W at h
  rw [eval_sub,eval_sub] at h
  change L.q⁻¹ ^ 4 * (L.H₁.eval L.q - L.H.eval L.q) ≤
    L.N⁻¹ ^ 4 * (L.H₁.eval L.N - L.H.eval L.N) at h
  rw [hv,zero_sub] at h
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith only [hp])
    (pow_pos (inv_pos.mpr L.qp) 4)) h

theorem tail_normal (t : ℝ) :
    t⁻¹ ^ 4 * (-L.H.eval t) = L.H.coeff 4 *
      (edge 0 L.η t * edge 0 L.B t * (edge 0 L.L₃ t * (-edge 0 L.o t))) := by
  have e : L.H.eval t = L.H.coeff 4 *
      ((t - L.η) * (t - L.B) * (t - L.L₃) * (t - L.o)) := L.ok.edge_eval true false t
  rw [e]
  simp only [edge,sub_zero,div_eq_mul_inv]
  ring

theorem tail_gap (ho : L.q < L.o) :
    1 / L.q - 1 / L.o < 1 / L.L₃ - 1 / L.N := by
  have h := L.tail_width
  rw [L.tail_normal,L.tail_normal] at h
  exact outer_gap (L.ok.zpos true false 0) (L.ηb.trans L.bB)
    (L.Bh.trans (L.hγ.trans L.γL₃)) L.L₃N L.Nq (lt_of_mul_lt_mul_left h (L.ok.top true false).le).le ho

end Row
end
end SPR.N9.Residues
