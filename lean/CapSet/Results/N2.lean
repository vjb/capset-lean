import CapSet.Basic

/-! Written by capset/prove.py. 4 points in dimension 2.
Found by the search.

  00 10 01 11
-/

namespace CapSet

def points_2_4 : List Nat := [
  0, 1, 3, 4]

theorem capSet_2_4 : IsCapSet (points_2_4.map (point 2)) 4 :=
  isCapSet_of_check (by decide +kernel)

#print axioms capSet_2_4

end CapSet
