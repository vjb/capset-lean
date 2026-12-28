/-!
# Cap sets: the definition, a fast check, and a proof that the check is right

Core Lean 4 only. `IsCapSet` is the mathematical statement; read that part to know what is claimed.
`check` is a yes/no function that is quick to run. `check_iff` proves that it says yes exactly when
the points really form a cap set of the given size, so the Lean kernel only has to run `check`.
-/

namespace CapSet

/-! ## What is claimed -/

/-- A point of `F_3^n`: `n` coordinates, each 0, 1 or 2. Adding in `Fin 3` wraps around at 3. -/
abbrev Point (n : Nat) := Fin n → Fin 3

/-- `x`, `y`, `z` are the three points of a line: start at `x` and step twice by some `d ≠ 0`. -/
def IsLine {n : Nat} (x y z : Point n) : Prop :=
  ∃ d : Point n, (∃ i, d i ≠ 0) ∧ ∀ i, y i = x i + d i ∧ z i = x i + d i + d i

/-- `S` lists exactly `size` different points, and no three of them make a line. -/
structure IsCapSet {n : Nat} (S : List (Point n)) (size : Nat) : Prop where
  distinct : S.Nodup
  length_eq : S.length = size
  no_line : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ IsLine x y z

/-! ## The check

Points are written as numbers: coordinate `i` is the digit of `3^i` in base 3. -/

def digit (c i : Nat) : Fin 3 := ⟨c / 3 ^ i % 3, Nat.mod_lt _ (by decide)⟩

def point (n c : Nat) : Point n := fun i => digit c i

/-- The one point that completes a line with `a` and `b`. -/
def third : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (6 - a % 3 - b % 3) % 3 + 3 * third n (a / 3) (b / 3)

def increasing : List Nat → Bool
  | [] => true
  | a :: l => l.all (fun b => Nat.blt a b) && increasing l

/-- The whole set as one number: bit `c` is 1 when `c` is in the list. Looking up a point is then a
single step for the kernel, where searching the list needed too much memory in dimension 6. -/
def mask : List Nat → Nat
  | [] => 0
  | c :: l => 2 ^ c ||| mask l

def noLineIn (n : Nat) (S : List Nat) (m : Nat) : Bool :=
  S.all fun a => S.all fun b => Nat.ble b a || !(m.testBit (third n a b))

def noLine (n : Nat) (S : List Nat) : Bool := noLineIn n S (mask S)

def check (n size : Nat) (S : List Nat) : Bool :=
  S.length == size && S.all (fun c => Nat.blt c (3 ^ n)) && increasing S && noLine n S

/-! ## Why the check is right -/

theorem digit_zero (c : Nat) : (digit c 0).val = c % 3 := by
  simp [digit]

theorem digit_succ (c i : Nat) : digit c (i + 1) = digit (c / 3) i := by
  apply Fin.ext
  show c / 3 ^ (i + 1) % 3 = c / 3 / 3 ^ i % 3
  rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem sum_zero_iff (x y z : Fin 3) : x + y + z = 0 ↔ (x.val + y.val + z.val) % 3 = 0 := by
  revert x y z; decide

theorem third_lt (n a b : Nat) : third n a b < 3 ^ n := by
  induction n generalizing a b with
  | zero => simp [third]
  | succ n ih =>
    have := ih (a / 3) (b / 3)
    simp only [third, Nat.pow_succ]
    omega

/-- `third` really completes the line. -/
theorem third_sum (n a b : Nat) :
    ∀ i, i < n → digit a i + digit b i + digit (third n a b) i = 0 := by
  induction n generalizing a b with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    cases i with
    | zero =>
      rw [sum_zero_iff, digit_zero, digit_zero, digit_zero]
      simp only [third]
      omega
    | succ i =>
      have step : third (n + 1) a b / 3 = third n (a / 3) (b / 3) := by
        simp only [third]
        omega
      rw [digit_succ, digit_succ, digit_succ, step]
      exact ih _ _ i (by omega)

/-- Nothing else does. -/
theorem eq_third (n a b c : Nat) (hc : c < 3 ^ n)
    (h : ∀ i, i < n → digit a i + digit b i + digit c i = 0) : c = third n a b := by
  induction n generalizing a b c with
  | zero => simp at hc; simp [third, hc]
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [sum_zero_iff, digit_zero, digit_zero, digit_zero] at h0
    have rest : c / 3 = third n (a / 3) (b / 3) := by
      apply ih
      · rw [Nat.pow_succ] at hc; omega
      · intro i hi
        have := h (i + 1) (by omega)
        rwa [digit_succ, digit_succ, digit_succ] at this
    simp only [third]
    omega

/-- Different numbers below `3^n` are different points. -/
theorem point_inj (n a b : Nat) (ha : a < 3 ^ n) (hb : b < 3 ^ n)
    (h : point n a = point n b) : a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have hd : ∀ i, i < n + 1 → digit a i = digit b i := fun i hi => congrFun h ⟨i, hi⟩
    have h0 : a % 3 = b % 3 := by
      have := congrArg Fin.val (hd 0 (by omega))
      rwa [digit_zero, digit_zero] at this
    have rest : a / 3 = b / 3 := by
      rw [Nat.pow_succ] at ha hb
      apply ih _ _ (by omega) (by omega)
      funext i
      have := hd (i.val + 1) (by omega)
      rwa [digit_succ, digit_succ] at this
    omega

/-- Three points are a line exactly when the first two differ and they add up to zero. -/
theorem isLine_iff {n : Nat} (x y z : Point n) :
    IsLine x y z ↔ x ≠ y ∧ ∀ i, x i + y i + z i = 0 := by
  constructor
  · rintro ⟨d, ⟨i, hi⟩, h⟩
    refine ⟨?_, ?_⟩
    · intro hxy
      apply hi
      have key : ∀ u v : Fin 3, u = u + v → v = 0 := by decide
      apply key (x i)
      have := (h i).1
      rwa [← hxy] at this
    · intro j
      have key : ∀ u v : Fin 3, u + (u + v) + (u + v + v) = 0 := by decide
      rw [(h j).1, (h j).2]
      exact key _ _
  · rintro ⟨hne, h⟩
    refine ⟨fun i => y i - x i, ?_, ?_⟩
    · apply Classical.byContradiction
      intro none
      apply hne
      funext i
      have key : ∀ u v : Fin 3, v - u = 0 → u = v := by decide
      apply key
      apply Classical.byContradiction
      intro hi
      exact none ⟨i, hi⟩
    · intro i
      have key : ∀ u v w : Fin 3, u + v + w = 0 →
          v = u + (v - u) ∧ w = u + (v - u) + (v - u) := by decide
      exact key _ _ _ (h i)

theorem increasing_iff (S : List Nat) : increasing S = true ↔ S.Pairwise (· < ·) := by
  induction S with
  | nil => simp [increasing]
  | cons a l ih => simp [increasing, List.pairwise_cons, ih]

theorem testBit_mask (S : List Nat) (i : Nat) : (mask S).testBit i = true ↔ i ∈ S := by
  induction S with
  | nil => simp [mask]
  | cons c l ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem noLine_iff (n : Nat) (S : List Nat) :
    noLine n S = true ↔ ∀ a ∈ S, ∀ b ∈ S, a < b → third n a b ∉ S := by
  simp only [noLine, noLineIn, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq]
  constructor
  · intro h a ha b hb hab hmem
    rcases h a ha b hb with h' | h'
    · omega
    · rw [(testBit_mask S _).mpr hmem] at h'
      cases h'
  · intro h a ha b hb
    rcases Nat.lt_or_ge a b with hab | hab
    · right
      cases hc : (mask S).testBit (third n a b) with
      | false => rfl
      | true => exact absurd ((testBit_mask S _).mp hc) (h a ha b hb hab)
    · exact Or.inl hab

/-- **The check is right.** It says yes exactly when the numbers are in range and in order, and the
points they stand for are a cap set of the stated size. -/
theorem check_iff (n size : Nat) (S : List Nat) :
    check n size S = true ↔
      (∀ c ∈ S, c < 3 ^ n) ∧ S.Pairwise (· < ·) ∧ IsCapSet (S.map (point n)) size := by
  have unfolded : check n size S = true ↔
      S.length = size ∧ (∀ c ∈ S, c < 3 ^ n) ∧ S.Pairwise (· < ·) ∧
        ∀ a ∈ S, ∀ b ∈ S, a < b → third n a b ∉ S := by
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.blt_eq,
      increasing_iff, noLine_iff, and_assoc]
  rw [unfolded]
  constructor
  · rintro ⟨hlen, hrange, hinc, hfree⟩
    refine ⟨hrange, hinc, ?_, by simpa using hlen, ?_⟩
    · show List.Pairwise (· ≠ ·) (S.map (point n))
      rw [List.pairwise_map]
      refine hinc.imp_of_mem ?_
      intro a b ha hb hab heq
      have := point_inj n a b (hrange a ha) (hrange b hb) heq
      omega
    · intro x hx y hy z hz hline
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hne, hsum⟩ := (isLine_iff _ _ _).mp hline
      have hsum' : ∀ i, i < n → digit a i + digit b i + digit c i = 0 :=
        fun i hi => hsum ⟨i, hi⟩
      have hab : a ≠ b := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · exact hfree a ha b hb hlt (eq_third n a b c (hrange c hc) hsum' ▸ hc)
      · refine hfree b hb a ha hgt (eq_third n b a c (hrange c hc) ?_ ▸ hc)
        intro i hi
        have comm : ∀ u v w : Fin 3, u + v + w = 0 → v + u + w = 0 := by decide
        exact comm _ _ _ (hsum' i hi)
  · rintro ⟨hrange, hinc, hcap⟩
    refine ⟨by simpa using hcap.length_eq, hrange, hinc, ?_⟩
    intro a ha b hb hab hmem
    apply hcap.no_line _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) _
      (List.mem_map_of_mem hmem)
    rw [isLine_iff]
    refine ⟨?_, fun i => third_sum n a b i i.isLt⟩
    intro heq
    have := point_inj n a b (hrange a ha) (hrange b hb) heq
    omega

/-- What the result files use: a passing check is a proof. -/
theorem isCapSet_of_check {n size : Nat} {S : List Nat} (h : check n size S = true) :
    IsCapSet (S.map (point n)) size :=
  ((check_iff n size S).mp h).2.2

end CapSet
