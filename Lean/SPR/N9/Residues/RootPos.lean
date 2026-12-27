import SPR.N9.Residues.TrueSigns

/-!
# Strict spectral values at roots of either block
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem other_ne (e i : Bool) (k : Fin 4) :
    (L.D.P (!e)).eval (L.D.z e i k) ≠ 0 := by
  have h (j : Fin 4) : L.D.z e i k - L.D.w (Bands.level (!e) j) ≠ 0 := by
    let r := Bands.level (!e) j
    have hp : 1 ≤ r := by unfold r Bands.level; omega
    have hb : r ≤ 8 := by cases e <;> simp [r,Bands.level] <;> omega
    have hm : r % 2 = e.toNat := by
      cases e <;> simp [r,Bands.level]
      omega
    apply sub_ne_zero.mpr
    rcases lt_or_ge r (Bands.level e k) with ht|ht
    · exact (L.ok.before e i k r hp hb hm ht).ne'
    have ht' : Bands.level e k < r := by cases e <;> simp [r,Bands.level] at ht ⊢ <;> omega
    exact (L.ok.after e i k r hp hb hm ht').ne
  rw [L.ok.weak_eval]
  exact mul_ne_zero (L.ok.lead _).ne' (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (h 0) (h 1)) (h 2)) (h 3))

theorem at_even (i j : Bool) (k : Fin 4) (hn : (L.D.A true j).eval (L.D.z false i k) ≠ 0) :
    0 < (L.D.Q i j).eval (L.D.z false i k) := by
  have ht := L.ok.zpos false i k
  apply lt_of_le_of_ne ((L.ok.sheet i j).nonneg _ ht.le)
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,L.ok.root,mul_zero,zero_add]
  exact Ne.symm (mul_ne_zero (mul_ne_zero ht.ne' (L.other_ne false i k)) hn)

theorem at_odd (i j : Bool) (k : Fin 4) (hn : (L.D.A false i).eval (L.D.z true j k) ≠ 0) :
    0 < (L.D.Q i j).eval (L.D.z true j k) := by
  apply lt_of_le_of_ne ((L.ok.sheet i j).nonneg _ (L.ok.zpos true j k).le)
  rw [Data.Q,eval_add,eval_mul,eval_mul,L.ok.root,mul_zero,add_zero]
  exact Ne.symm (mul_ne_zero (L.other_ne true j k) hn)

end Row
end
end SPR.N9.Residues
