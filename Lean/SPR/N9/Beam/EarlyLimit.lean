import SPR.N9.Beam.EarlyCancel
import SPR.N9.Beam.RootBound

/-!
# Taking the strict square root of the two-contact cost
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem AcZ : P.A P.L.c * P.Z = P.Z - P.m := by
  rw [A,sub_mul,one_mul,mul_right_comm,P.Ic,one_mul]

theorem Δlimit : (1 + P.t) * P.Δ < 1 - P.t := by
  have h := P.shrink
  have he : P.A P.L.π = P.A P.L.c + P.Δ * P.m := by
    unfold A Δ
    ring
  rw [he,mul_assoc] at h
  apply early_root_cost P.mp P.m1 P.Zp P.Z1 P.tp P.t₂ P.Δp P.AcZ
  · refine h.trans ?_
    have h₀ : 0 < P.N := P.step_pos.trans P.Nbounds.1
    exact mul_lt_of_lt_one_right P.Ac
      ((mul_lt_of_lt_one_right P.Mp (sub_lt_self _ (mul_pos h₀ P.mp))).trans
        (sub_lt_self _ (mul_pos P.Mpos P.mp)))
  have hu := joint_square P.mp P.Mp P.Np P.slope
  linarith only [h,mul_lt_mul_of_pos_left hu P.Ac]

theorem lamK : (1 + P.t) * (1 - P.K) < 2 * (1 - P.lam * P.t) := by
  have hs : P.M + P.N < P.S * (1 + P.K) := by
    have he := P.Md
    rw [P.Id] at he
    have hf := P.Nbounds.2
    rw [P.IB] at hf
    linarith only [he,hf,mul_lt_mul_of_pos_left P.D1 P.Sp]
  have hh := mul_lt_mul_of_pos_left (P.slope.trans hs) (add_pos one_pos P.tp)
  apply lt_of_mul_lt_mul_left _ P.Sp.le
  linarith only [P.Δlimit,hh,congrArg (fun z => P.t * z) P.lS]

theorem lamt : P.lam * P.t < 1 := by
  linarith only [P.lamK,mul_pos (add_pos one_pos P.tp) (sub_pos.mpr P.K1)]

theorem Iπ : P.I P.L.π * (1 - P.q) < 1 := by
  have he : P.S * (1 - P.q) = P.X := by linarith only [P.qS]
  rw [I,mul_comm P.S,mul_assoc,he,P.inv_eq,inv_mul_lt_iff₀ (P.loc_pos P.L.aπ),mul_one]
  exact P.loc_mono P.L.rξ P.L.ξπ

end View

end
end SPR.N9.Beam

