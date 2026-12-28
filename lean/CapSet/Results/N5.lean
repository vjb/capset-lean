import CapSet.Basic

/-! Written by capset/prove.py. 42 points in dimension 5.
Found by the search.

  11000 02000 12000 11100 02100 12100 11010 02010 12010 11110 02110 12110
  00220 01220 21220 11001 02001 12001 11101 02101 12101 11011 02011 12011
  11111 02111 12111 00221 01221 21221 00202 01202 21202 00212 01212 21212
  00022 01022 21022 00122 01122 21122
-/

namespace CapSet

def points_5_42 : List Nat := [
  4, 6, 7, 13, 15, 16, 31, 33, 34, 40, 42, 43, 72, 75, 77, 85, 87, 88, 94, 96, 97, 112, 114,
  115, 121, 123, 124, 153, 156, 158, 180, 183, 185, 207, 210, 212, 216, 219, 221, 225, 228,
  230]

theorem capSet_5_42 : IsCapSet (points_5_42.map (point 5)) 42 :=
  isCapSet_of_check (by decide +kernel)

#print axioms capSet_5_42

end CapSet
