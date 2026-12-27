import SPR.N9.Billing.Mix

/-!
# Comparing the odd width with the first upper odd polynomial
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def j (x : ℝ) := ψ S.L.d S.L.k S.L.h x
def U (x : ℝ) := (S.L.u - x) * (S.L.v - x)
def d₀ := S.a - S.L.r

theorem dp : 0 < S.d₀ := S.L.mp

theorem jp {x : ℝ} (hx : x < S.L.d) : 0 < S.j x := positive_ψ hx S.L.dk S.L.kh
theorem Up {x : ℝ} (hx : x < S.L.u) : 0 < S.U x :=
  mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans S.L.uv))
theorem wave_eq (x : ℝ) : PolePair.W S.L.u S.L.v x = (S.U x) ^ 2 := by
  rw [PolePair.W,U]
  ring

theorem at_a : S.U S.a = S.L.v - S.a := by rw [U,S.ueq,one_mul]

theorem upper :
    S.odd S.a * S.d₀ * (S.U S.a) ^ 2 < S.a * S.j S.a * (S.L.ξ - S.a) * (S.L.A - S.a) := by
  have h₀ : S.O.eval S.a < S.L.H₁.eval S.a := by
    rw [O,Frame.W,Data.W,eval_sub]
    exact sub_lt_self _ (S.L.ok.first true false S.L.aη)
  rw [S.L.readH₁,← neg_sub S.L.ξ,← neg_sub S.L.A,neg_mul_neg] at h₀
  have h₁ := S.L.θp
  have h₂ := S.dp
  have h₃ := sub_pos.mpr S.L.aN
  have h₄ := sub_pos.mpr S.L.aW₄
  have h₅ := S.Up S.L.au
  have h₆ := S.L.ap
  have h₇ := S.jp S.L.ad
  change (S.a * S.j S.a * S.O.eval S.a /
    (S.L.θ * S.d₀ * PolePair.W S.L.u S.L.v S.a * (S.L.N - S.a) * (S.L.W₄ - S.a))) * _ * _ < _
  rw [S.wave_eq]
  field_simp
  convert h₀ using 1
  simp only [sub_eq_add_neg]
  ac_rfl

theorem start_eq :
    S.L.start * (S.U S.L.r) ^ 2 =
      S.L.r * (S.L.c - S.L.r) * S.j S.L.r * (S.L.ξ - S.L.r) * (S.L.A - S.L.r) := by
  have h₁ := sub_pos.mpr S.L.rs
  have h₂ := S.Up S.L.ru
  rw [Frame.start,Frame.P₁,SplitGain.low,PolePair.value,PolePair.M,← neg_sub S.L.ξ,
    ← neg_sub S.L.A,neg_mul_neg,S.wave_eq,j]
  field_simp

theorem end_eq :
    S.L.P₂ * (S.L.s - S.L.r) * (S.U S.L.s) ^ 2 =
      S.L.s * (S.L.s - S.L.c) * S.j S.L.s * (S.L.s - S.L.ξ) * (S.L.A - S.L.s) := by
  have h₁ := sub_pos.mpr S.L.rs
  have h₂ := S.Up S.L.su
  rw [Frame.P₂,second,PolePair.value,PolePair.M,← neg_sub S.L.A,mul_neg,S.wave_eq,j]
  field_simp

end Site

end
end SPR.N9.Billing

