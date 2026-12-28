import CapSet.Basic

/-! Written by capset/prove.py. 20 points in dimension 4.
Found by the search.

  2000 1100 1010 1110 1020 0120 1001 1101 0011 1111 0211 1211
  0021 0121 1002 0102 0012 0112 0022 2122
-/

namespace CapSet

def points_4_20 : List Nat := [
  2, 4, 10, 13, 19, 21, 28, 31, 36, 40, 42, 43, 45, 48, 55, 57, 63, 66, 72, 77]

theorem capSet_4_20 : IsCapSet (points_4_20.map (point 4)) 20 :=
  isCapSet_of_check (by decide +kernel)

#print axioms capSet_4_20

end CapSet
