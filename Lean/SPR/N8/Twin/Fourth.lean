import SPR.N8.Twin.Rebase
import SPR.N8.Twin.Switch
import SPR.N8.Twin.Separation
import SPR.N8.Twin.Coefficients
import SPR.N8.Twin.EvenWidth

/-!
# The fourth pair gives the late centre on the neighbouring sheet

Use the same quartic for both chord inequalities. The two split
quadratics are exchanged only after the test of their centres.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

variable (A : Central.Data)

theorem fourth (hh : A.u - A.b < A.a - A.r) :
    ∃ L M : Pair, A.x + A.y < 2 * M.m ∧
      ∀ t, A.S.eval t = A.S.coeff 8 * L.val t * M.val t * (A.v - t) ^ 2 * (A.u - t) ^ 2 := by
  obtain ⟨L,M,hf⟩ := Twin.split A.fact.degree A.pos A.fact.ray
  have ht (t) : readingAt A t = block L M A.r t := by
    rw [readingAt,Central.J,hf,mul_assoc,mul_div_cancel_left₀ _ A.pos.ne']
    rfl
  have he := rise_at A hh
  have hl := fall_at A
  rw [ht,ht] at he hl
  have hs (t) := (A.fact.factor t).trans (congrArg (fun z => z*(A.v-t)^2*(A.u-t)^2) (hf t))
  simp only [A.fact.top] at hs
  rcases switch A.rp A.ra A.ab A.bx A.xy he hl with h|h
  · refine ⟨M,L,h,fun t => ?_⟩
    rw [hs,mul_right_comm (A.S.coeff 8) (L.val t)]
  · exact ⟨L,M,h,hs⟩

variable {S Q : ℝ[X]} (P : Data S Q)

/-- The four leading even-width payments cannot exhaust the scale.
This also applies when positivity is not immediate from the physical degree. -/
theorem Data.qtop (P : Data S Q) : 0 < Q.coeff 8 := by
  have ht := P.price P.free
  have hc := P.width_charge
  unfold Data.allowance Data.move at ht
  have hf : P.e 4 < 1 := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 5*P.k+P.W by
      linarith only [P.kp,P.wp])
    linarith only [ht,hc,hh,P.ak,P.vk,P.uk,P.ap,P.wp,P.en 3,le_max_left 0 (P.B.m-P.l)]
  have hp := (div_lt_one P.fp).mp hf
  have hz := (width_coeff P.ew.degree P.gap).1
  linarith only [hz,P.top_eq,mul_lt_mul_of_pos_left hp P.pp]

/-- The data needed from either terminal block. -/
structure Neighbour where
  L : Pair
  M : Pair
  late : P.Late M.m
  fact : ∀ t, Q.eval t = Q.coeff 8*L.val t*M.val t*(P.y-t)^2*(P.x-t)^2

theorem from_four (he : A.S = Q) (hr : A.r = P.r) (ha : A.a = P.u) (hb : A.b = P.v)
    (hu : A.u = P.x) (hv : A.v = P.y) (hd : A.d = P.d) (hk : P.z < A.k) :
    Nonempty (Neighbour P) := by
  have ht := P.separation
  unfold Data.Δ at ht
  have hh : A.u-A.b < A.a-A.r := by
    rw [hu,hb,ha,hr]
    linarith only [ht,P.uv,P.vx,P.ra]
  obtain ⟨L,M,hl,hf⟩ := fourth A hh
  rw [he,hu,hv] at hf
  have h₁ := A.dx
  have h₂ := A.ky
  rw [hd] at h₁
  refine ⟨⟨L,M,⟨by linarith only [h₁,A.xy,hl],?_⟩,hf⟩⟩
  have h₃ : P.z < A.y := by
    exact hk.trans h₂
  linarith only [P.hz,h₃,hl,P.yd,h₁]

end
end SPR.N8.Twin
