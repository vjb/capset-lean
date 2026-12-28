import CapSet.Basic

/-! Written by capset/prove.py. 2 points in dimension 1.
Found by the search.

  0 1
-/

namespace CapSet

def points_1_2 : List Nat := [
  0, 1]

theorem capSet_1_2 : IsCapSet (points_1_2.map (point 1)) 2 :=
  isCapSet_of_check (by decide +kernel)

#print axioms capSet_1_2

end CapSet
