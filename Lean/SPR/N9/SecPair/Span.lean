import SPR.N9.SecPair.Jet

/-!
# Second divided differences with either repeated argument
-/
namespace SPR.N9.SecPair
noncomputable section

structure Span where
  p : ℝ
  q : ℝ
  lt : p < q

namespace Span
variable (P : Span)

def gap := P.q - P.p
theorem pos : 0 < P.gap := sub_pos.mpr P.lt

def node (b : Bool) := if b then P.q else P.p
def X : Jet := fun b => ⟨P.node b,1⟩
def shift (c : ℝ) : Jet := P.X - const c

@[simp] theorem low : P.node false = P.p := rfl
@[simp] theorem high : P.node true = P.q := rfl
theorem lower (i : Bool) : P.p ≤ P.node i := by cases i; exact le_rfl; exact P.lt.le
theorem upper (i : Bool) : P.node i ≤ P.q := by cases i; exact P.lt.le; exact le_rfl
@[simp] theorem val_X (i : Bool) : val P.X i = P.node i := rfl
@[simp] theorem dot_X (i : Bool) : dot P.X i = 1 := rfl
@[simp] theorem val_shift (a : ℝ) (i : Bool) : val (P.shift a) i = P.node i - a := rfl
@[simp] theorem dot_shift (a : ℝ) (i : Bool) : dot (P.shift a) i = 1 := by simp [shift]

theorem away {a : ℝ} (ha : a < P.p) (b : Bool) : 0 < val (P.shift a) b :=
  sub_pos.mpr (ha.trans_le (P.lower b))

theorem inverse {a : ℝ} (ha : a < P.p) : P.shift a * (P.shift a)⁻¹ = 1 :=
  cancel (fun i => (P.away ha i).ne')

def line (F : Jet) := (val F true - val F false) / P.gap
def fore (b : Bool) (F : Jet) := if b then P.line F else dot F false
def aft (b : Bool) (F : Jet) := if b then dot F true else P.line F
def dd (b : Bool) (F : Jet) := (P.aft b F - P.fore b F) / P.gap

theorem sec (F : Jet) : P.gap * P.line F = val F true - val F false :=
  mul_div_cancel₀ _ P.pos.ne'

theorem second (b : Bool) (F : Jet) :
    P.gap * P.dd b F = P.aft b F - P.fore b F := mul_div_cancel₀ _ P.pos.ne'

end Span

end
end SPR.N9.SecPair
