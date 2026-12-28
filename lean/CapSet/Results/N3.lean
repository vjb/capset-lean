import CapSet.Basic

/-! Written by capset/prove.py. 9 points in dimension 3.
Found by the search.

  000 010 120 001 011 121 102 112 222
-/

namespace CapSet

def points_3_9 : List Nat := [
  0, 3, 7, 9, 12, 16, 19, 22, 26]

theorem capSet_3_9 : IsCapSet (points_3_9.map (point 3)) 9 :=
  isCapSet_of_check (by decide +kernel)

#print axioms capSet_3_9

end CapSet
