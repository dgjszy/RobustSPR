import SPR.N9.Tariff.Sound
import SPR.N9.Tariff.Table
import SPR.N8.Scale44.Inputs

/-!
# Nonic contradiction on the full five-dimensional domain
-/

namespace SPR.N9.Tariff

noncomputable section

open SPR.N8.Certificate.Grid
open SPR.N8.Price44
open SPR.N8.Price44.Test

open SPR.N8.Scale44

theorem impossibleLedger {A : Model} (E : Ledger A) : False := by
  have unit {x : ℝ} (h : 0 < x) (k : x < 1) : (⟨0,1,1⟩ : Span).Has x := by
    refine ⟨⟨h.le,?_⟩,⟨h.le,?_⟩⟩ <;> simp [Span.lo,Span.hi,h.le,k.le]
  have hi : In (point A) initial := by
    intro k
    match k with
    | 0 => exact unit A.ip A.i1
    | 1 => exact unit A.bp A.b1
    | 2 => exact unit A.jp A.j1
    | 3 => exact unit A.dp A.d1
    | _+4 => exact unit A.Hp A.H1
  exact tree _ (fun i j _ hb => sound ⟨E.toEarlyInputs,hb⟩ E i j) hi

/-- The nonic degree leaves one linear factor after the four lower contacts. -/
structure Charges (G : Geometry) : Prop where
  first : G.g * (G.m + (1 - G.m) / G.k) ^ 2 < G.H * (G.δ + G.V + G.m * G.F * G.ψ ((1 + G.J) / 2))
  second : G.g * (1 - G.z * G.H) * G.J * G.δ < G.F * G.H * G.l₀ * (1 - G.b) * G.k ^ 2
  interior : ∀ x : ℝ, 0 < x → x < 1 →
    G.θ * (1 - x) * (1 - x * G.t) ^ 2 * (1 + x * G.δ / (G.m * G.F)) < (1 - x * G.k) ^ 2

theorem close {G : Geometry} (E : Early G) (Q : Charges G) : False := by
  have hp : 0 < (1 + G.J) / 2 := by linarith only [G.Jpos]
  have ht : (1 + G.J) / 2 < 1 := by linarith only [G.J1]
  apply impossibleLedger (A := calibrated E hp ht)
  refine ⟨common E hp ht,?_,?_,?_,?_,?_⟩
  all_goals
    dsimp only [Model.psi,Model.theta,Model.v,Model.l,Model.m,calibrated]
    try simp only [G.m_eq,G.l_eq,G.theta_eq]
  · unfold Geometry.P Geometry.v
    have h := G.Jpos
    field_simp
  · exact G.vk
  · exact Q.first
  · exact Q.second
  · exact Q.interior

end
end SPR.N9.Tariff

