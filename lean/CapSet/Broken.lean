import CapSet.Basic

/-! Deliberately broken examples. Lean proves that none of them is a cap set. -/

namespace CapSet.Broken

/-- 00, 10 and 20 are a line. -/
def hiddenLine : List Nat := [0, 1, 2, 4]

theorem hiddenLine_rejected : check 2 4 hiddenLine = false := by decide +kernel

theorem hiddenLine_not_capSet : ¬ IsCapSet (hiddenLine.map (point 2)) 4 := by
  intro h
  have yes := (check_iff 2 4 hiddenLine).mpr ⟨by decide, by decide, h⟩
  rw [hiddenLine_rejected] at yes
  cases yes

/-- A real cap set, but of 4 points, not 5. -/
theorem falseSize_not_capSet : ¬ IsCapSet ([0, 1, 3, 4].map (point 2)) 5 :=
  fun h => absurd h.length_eq (by decide)

/-- The same point twice. -/
theorem duplicate_not_capSet : ¬ IsCapSet ([0, 0].map (point 2)) 2 := by
  intro h
  have := h.distinct
  simp at this

end CapSet.Broken
