import SPR.N9.Radial.Time

/-!
# Read the two coefficient certificates in the original gaps
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

def side (lower : Bool) := if lower then P.q * V₀ P else 1
def den (lower : Bool) := P.p * v₀ P * side P lower
def mix (lower : Bool) :=
  if lower then u P * (space P - w P) * k₀ P * P.p * v₀ P +
    P.U * w P * j₀ P * side P lower else P.U * j₀ P

def start (l : Bool) := u P * P.U * W P l * den P l +
  P.U * P.gap * part P l * j₀ P * side P l

def due (l : Bool) (A B : ℝ) :=
  start P l * point P l * B + (A * W P l - B * point P l * b P) * mix P l
def base (l : Bool) := W P l * den P l * point P l
def cost (A B : ℝ) := B * (P.q^2 - t P * P.q) * 2 * P.U + P.h * (A - B * t P * b P)

def certified (l : Bool) (A B : ℝ) :=
  0 ≤ (due P l A B * 2 * P.U - base P l * cost P A B) * (P.h * P.L * E P) +
    base P l * B * 2 * P.U * D P^2 * vol P

theorem result (l : Bool) :
    ∃ A B : ℝ, 0 < B ∧ A / B = Table.floor P ∧ certified P l A B := by
  obtain ⟨A,B,hb,he,hr⟩ := First.bound l (radius P)
  have hd : P.h + D P = P.d := by unfold Frame.h D Frame.d; ring
  have hg : P.d + P.i = P.g := by unfold Frame.d; ring
  have hl : P.h + t P + R P = P.L := by unfold Frame.h t R Frame.L; ring
  have ht : t P + R P + j P = b P := by unfold t R j b Desk.b; ring
  have hv : P.d + t P = v P := by unfold Frame.d t v; ring
  have hV : P.d + b P = P.V := by unfold Frame.d b Desk.b Frame.V; ring
  have hu : P.h + t P = u P := by unfold Frame.h t u; ring
  have hU : P.h + b P = P.U := by unfold Frame.h b Desk.b Frame.U; ring
  have hp : P.g + t P = P.p := by unfold t; ring
  have hq : P.g + b P = P.q := Desk.bs P
  have hx : R P + j P = P.gap := by unfold R j Span.gap; ring
  rw [hd,hg,ht] at he
  refine ⟨A,B,hb,he,?_⟩
  simp only [First.form,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,hd,hg,ht,hv,hV,hU,
    hp,hq,hx,hu,show u P + R P = P.L by rw [← hu,hl]] at hr
  cases l <;> simp only [Bool.false_eq_true,if_true,if_false] at hr <;> exact hr

end Lane

end
end SPR.N9.Radial
