import CapSet.Basic
import CapSet.Results.N1
import CapSet.Results.N2
import CapSet.Results.N3
import CapSet.Results.N4

/-!
# No larger cap set exists in dimensions 1 to 4

`Basic.lean` shows that a given set is a cap set. This file shows that nothing bigger exists: the
maximum is 2, 4, 9 and 20 points. The results are the four theorems at the end.

The method is counting, not a search. A direction `v` cuts the space into three parallel slices:
the points where `v · x` is 0, 1 and 2. Suppose a cap set had one point too many.

* Each slice is a copy of the space one dimension down, so it holds at most the maximum from there.
* Two different points share a slice in a fixed number of directions, so the squares of the slice
  sizes, added over every direction, have a known total. In dimensions 2 and 3 that total is more
  than the slices can hold.
* In dimension 4 we also count triples. The totals then force every direction to split the 21
  points as 7+7+7 or 9+9+3. The squares are 147 and 171, so 40 directions would need to reach 6300
  with 17 and a half splits of the second kind.

The argument for dimensions 3 and 4 is from Davis and Maclagan, "The Card Game SET", *Mathematical
Intelligencer* 25, 2003, who count the same pairs and triples. The Lean proof is written here.
-/

namespace CapSet

/-! ## Adding up over a list -/

def total {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + total l f

theorem total_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem total_add {α : Type} (l : List α) (f g : α → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, ih]; omega

theorem total_const {α : Type} (l : List α) (c : Nat) : total l (fun _ => c) = c * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, ih, List.length_cons, Nat.mul_succ]; omega

theorem total_mul {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    total l (fun a => c * f a) = c * total l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, ih, Nat.mul_add]

theorem total_le {α : Type} {l : List α} {f : α → Nat} {c : Nat} (h : ∀ a ∈ l, f a ≤ c) :
    total l f ≤ c * l.length := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [total, List.length_cons, Nat.mul_succ]
    omega

/-- Counting the same table by rows or by columns gives the same total. -/
theorem total_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp only [total]; rw [total_const]; simp
  | cons a l ih => simp only [total, ih, total_add]

theorem total_filter {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    total l (fun a => if p a then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total, ih, List.filter_cons]
    by_cases h : p a <;> simp [h] <;> omega

/-- One entry is `A` and every other entry is `B`. -/
theorem total_one {α : Type} {l : List α} {f : α → Nat} {s : α} {A B : Nat} (hl : l.Nodup)
    (hs : s ∈ l) (hA : f s = A) (hB : ∀ a ∈ l, a ≠ s → f a = B) :
    total l f + B = A + B * l.length := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    simp only [total, List.length_cons, Nat.mul_succ]
    by_cases has : a = s
    · subst has
      have rest : total l f = B * l.length := by
        rw [← total_const l B]
        exact total_congr fun b hb => hB b (by simp [hb]) fun e => hl'.1 (e ▸ hb)
      omega
    · have := ih hl'.2 ((List.mem_cons.mp hs).resolve_left (Ne.symm has))
        fun b hb => hB b (by simp [hb])
      have := hB a (by simp) has
      omega

/-- Two entries are `A` and every other entry is `B`. -/
theorem total_two {α : Type} {l : List α} {f : α → Nat} {s t : α} {A B : Nat} (hl : l.Nodup)
    (hs : s ∈ l) (ht : t ∈ l) (hst : s ≠ t) (hAs : f s = A) (hAt : f t = A)
    (hB : ∀ a ∈ l, a ≠ s → a ≠ t → f a = B) :
    total l f + 2 * B = 2 * A + B * l.length := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    simp only [total, List.length_cons, Nat.mul_succ]
    by_cases has : a = s
    · subst has
      have := total_one (f := f) hl'.2 ((List.mem_cons.mp ht).resolve_left (Ne.symm hst)) hAt
        fun b hb hbt => hB b (by simp [hb]) (fun e => hl'.1 (e ▸ hb)) hbt
      omega
    · by_cases hat : a = t
      · subst hat
        have := total_one (f := f) hl'.2 ((List.mem_cons.mp hs).resolve_left hst) hAs
          fun b hb hbs => hB b (by simp [hb]) hbs (fun e => hl'.1 (e ▸ hb))
        omega
      · have := ih hl'.2 ((List.mem_cons.mp hs).resolve_left (Ne.symm has))
          ((List.mem_cons.mp ht).resolve_left (Ne.symm hat)) fun b hb => hB b (by simp [hb])
        have := hB a (by simp) has hat
        omega

/-! ## Directions and slices -/

def dot : {n : Nat} → Point n → Point n → Fin 3
  | 0, _, _ => 0
  | _ + 1, v, x => v 0 * x 0 + dot (fun i => v i.succ) (fun i => x i.succ)

def cons {n : Nat} (a : Fin 3) (x : Point n) : Point (n + 1) := Fin.cases a x

def allPoints : (n : Nat) → List (Point n)
  | 0 => [fun _ => 0]
  | n + 1 => [0, 1, 2].flatMap fun a => (allPoints n).map (cons a)

/-- One vector per direction: the first coordinate that isn't 0 is 1. -/
def directions : (n : Nat) → List (Point n)
  | 0 => []
  | n + 1 => (allPoints n).map (cons 1) ++ (directions n).map (cons 0)

theorem mem_allPoints {n : Nat} (x : Point n) : x ∈ allPoints n := by
  induction n with
  | zero =>
    have : x = fun _ => 0 := funext fun i => i.elim0
    simp [allPoints, this]
  | succ n ih =>
    simp only [allPoints, List.mem_flatMap, List.mem_map]
    refine ⟨x 0, ?_, fun i => x i.succ, ih _, ?_⟩
    · have key : ∀ a : Fin 3, a ∈ [0, 1, 2] := by decide
      exact key _
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [cons]

theorem dot_add {n : Nat} (v x y : Point n) :
    dot v (fun i => x i + y i) = dot v x + dot v y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have key : ∀ v x y p q : Fin 3, v * (x + y) + (p + q) = v * x + p + (v * y + q) := by decide
    simp only [dot]
    rw [ih (fun i => v i.succ) (fun i => x i.succ) (fun i => y i.succ)]
    exact key _ _ _ _ _

theorem dot_sub {n : Nat} (v x y : Point n) :
    dot v (fun i => x i - y i) = dot v x - dot v y := by
  have h := dot_add v (fun i => x i - y i) y
  have back : (fun i => x i - y i + y i) = x := by
    have key : ∀ a b : Fin 3, a - b + b = a := by decide
    funext i; exact key _ _
  rw [back] at h
  have key : ∀ a b c : Fin 3, a = b + c → b = a - c := by decide
  exact key _ _ _ h

theorem dot_zero {n : Nat} (v x : Point n) (h : ∀ i, x i = 0) : dot v x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have key : ∀ a : Fin 3, a * 0 + 0 = 0 := by decide
    simp only [dot]
    rw [h 0, ih (fun i => v i.succ) (fun i => x i.succ) fun i => h i.succ]
    exact key _

/-- If `x` is 0 everywhere except perhaps coordinate `j`, only that coordinate counts. -/
theorem dot_single {n : Nat} (v x : Point n) (j : Fin n) (h : ∀ i, i ≠ j → x i = 0) :
    dot v x = v j * x j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [dot]
    revert h
    refine Fin.cases ?_ (fun k => ?_) j
    · intro h
      rw [dot_zero _ _ fun i => h i.succ (Fin.succ_ne_zero i)]
      have key : ∀ a : Fin 3, a + 0 = a := by decide
      exact key _
    · intro h
      rw [h 0 (Ne.symm (Fin.succ_ne_zero k)), ih (fun i => v i.succ) (fun i => x i.succ) k
        fun i hi => h i.succ fun e => hi (Fin.succ_inj.mp e)]
      have key : ∀ a b : Fin 3, a * 0 + b = b := by decide
      exact key _ _

/-- A coordinate that `v` can see is settled by the others. -/
theorem zero_of_dot {n : Nat} {v x : Point n} {j : Fin n} (hv : v j ≠ 0) (hd : dot v x = 0)
    (h : ∀ i, i ≠ j → x i = 0) : ∀ i, x i = 0 := by
  intro i
  by_cases hij : i = j
  · subst hij
    have key : ∀ a b : Fin 3, a ≠ 0 → a * b = 0 → b = 0 := by decide
    exact key _ _ hv (dot_single v x i h ▸ hd)
  · exact h i hij

/-- Forget coordinate `j`. -/
def drop {n : Nat} (j : Fin (n + 1)) (x : Point (n + 1)) : Point n :=
  fun i => if i.val < j.val then x i.castSucc else x i.succ

theorem drop_all {n : Nat} {j : Fin (n + 1)} {P : Fin (n + 1) → Prop}
    (h : ∀ i : Fin n, if i.val < j.val then P i.castSucc else P i.succ) : ∀ i, i ≠ j → P i := by
  intro i hij
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := h ⟨i.val, by omega⟩
    simpa [hlt] using this
  · have := h ⟨i.val - 1, by omega⟩
    have hnot : ¬ i.val - 1 < j.val := by omega
    have back : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := by
      apply Fin.ext; simp only [Fin.val_succ]; omega
    simpa [hnot, back] using this

/-! ## Two easy facts about cap sets -/

/-- Any part of a cap set is a cap set. -/
theorem IsCapSet.take {n : Nat} {S : List (Point n)} {size k : Nat} (h : IsCapSet S size)
    (hk : k ≤ size) : IsCapSet (S.take k) k where
  distinct := h.distinct.sublist (List.take_sublist k S)
  length_eq := by rw [List.length_take, h.length_eq]; omega
  no_line := fun x hx y hy z hz =>
    h.no_line x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy) z (List.mem_of_mem_take hz)

/-- How many points of `S` lie in slice `c` of direction `v`. -/
def slice {n : Nat} (S : List (Point n)) (v : Point n) (c : Fin 3) : Nat :=
  total S fun x => if dot v x = c then 1 else 0

theorem sub_self3 : ∀ c : Fin 3, c - c = 0 := by decide
theorem add_self3 : ∀ c : Fin 3, c + c + c = 0 := by decide

/-- Flattening a slice by one coordinate leaves a cap set, so the bound from one dimension down
applies to it. -/
theorem slice_le {n m size : Nat} {S : List (Point (n + 1))} (hS : IsCapSet S size)
    (below : ∀ (T : List (Point n)) (k : Nat), IsCapSet T k → k ≤ m) {v : Point (n + 1)}
    {j : Fin (n + 1)} (hv : v j ≠ 0) (c : Fin 3) : slice S v c ≤ m := by
  unfold slice
  rw [total_filter]
  have mem : ∀ x, x ∈ S.filter (fun x => dot v x = c) → x ∈ S ∧ dot v x = c := by
    intro x hx; simpa using hx
  have inj : ∀ x y, dot v x = c → dot v y = c → drop j x = drop j y → x = y := by
    intro x y hx hy hxy
    have off : ∀ i, i ≠ j → x i - y i = 0 := by
      refine drop_all (P := fun i => x i - y i = 0) fun i => ?_
      have key : ∀ a b : Fin 3, a = b → a - b = 0 := by decide
      have hi := congrFun hxy i
      unfold drop at hi
      split <;> rename_i hc <;> simp only [hc, ite_true, ite_false] at hi <;> exact key _ _ hi
    have all := zero_of_dot (x := fun i => x i - y i) hv
      (by rw [dot_sub, hx, hy]; exact sub_self3 c) off
    funext i
    have key : ∀ a b : Fin 3, a - b = 0 → a = b := by decide
    exact key _ _ (all i)
  refine below ((S.filter fun x => dot v x = c).map (drop j)) _ ⟨?_, by simp, ?_⟩
  · show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    refine (hS.distinct.sublist List.filter_sublist).imp_of_mem ?_
    intro a b ha hb hab heq
    exact hab (inj a b (mem a ha).2 (mem b hb).2 heq)
  · intro x' hx y' hy z' hz hline
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp hy
    obtain ⟨z, mz, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hne, hsum⟩ := (isLine_iff _ _ _).mp hline
    refine hS.no_line x (mem x mx).1 y (mem y my).1 z (mem z mz).1 ((isLine_iff _ _ _).mpr
      ⟨fun e => hne (by rw [e]), ?_⟩)
    refine zero_of_dot (x := fun i => x i + y i + z i) hv ?_ ?_
    · rw [dot_add v (fun i => x i + y i) z, dot_add, (mem x mx).2, (mem y my).2, (mem z mz).2]
      exact add_self3 c
    · refine drop_all (P := fun i => x i + y i + z i = 0) fun i => ?_
      have hi := hsum i
      unfold drop at hi
      split <;> rename_i hc <;> simpa only [hc, ite_true, ite_false] using hi

/-! ## The counts -/

/-- Adding `g` of the slice each point is in, slice by slice. -/
theorem total_by_slice {n : Nat} (S : List (Point n)) (v : Point n) (g : Fin 3 → Nat) :
    total S (fun x => g (dot v x)) =
      g 0 * slice S v 0 + g 1 * slice S v 1 + g 2 * slice S v 2 := by
  unfold slice
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [total, ih, Nat.mul_add]
    have key : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases key (dot v a) with h | h | h <;> simp [h] <;> omega

theorem slices_add {n : Nat} (S : List (Point n)) (v : Point n) :
    slice S v 0 + slice S v 1 + slice S v 2 = S.length := by
  have := total_by_slice S v fun _ => 1
  rw [total_const] at this
  omega

def squares {n : Nat} (S : List (Point n)) (v : Point n) : Nat :=
  slice S v 0 * slice S v 0 + slice S v 1 * slice S v 1 + slice S v 2 * slice S v 2

def cubes {n : Nat} (S : List (Point n)) (v : Point n) : Nat :=
  slice S v 0 * slice S v 0 * slice S v 0 + slice S v 1 * slice S v 1 * slice S v 1 +
    slice S v 2 * slice S v 2 * slice S v 2

/-- 1 if `x` and `y` are in the same slice of direction `v`, and 0 if not. -/
def same {n : Nat} (v x y : Point n) : Nat := if dot v y = dot v x then 1 else 0

/-- In how many directions `x` and `y` share a slice. -/
def shared {n : Nat} (x y : Point n) : Nat := total (directions n) fun v => same v x y

/-- In how many directions `x`, `y` and `z` all share a slice. -/
def shared3 {n : Nat} (x y z : Point n) : Nat :=
  total (directions n) fun v => same v x y * same v x z

theorem total_squares {n : Nat} (S : List (Point n)) :
    total (directions n) (squares S) = total S fun x => total S fun y => shared x y := by
  have h : ∀ v, squares S v = total S fun x => total S fun y => same v x y :=
    fun v => (total_by_slice S v (slice S v)).symm
  rw [total_congr fun v _ => h v, total_swap]
  exact total_congr fun x _ => total_swap _ _ _

theorem total_cubes {n : Nat} (S : List (Point n)) :
    total (directions n) (cubes S) =
      total S fun x => total S fun y => total S fun z => shared3 x y z := by
  have h : ∀ v, cubes S v =
      total S fun x => total S fun y => total S fun z => same v x y * same v x z := by
    intro v
    refine (total_by_slice S v fun c => slice S v c * slice S v c).symm.trans
      (total_congr fun x _ => ?_)
    show slice S v (dot v x) * total S (same v x) = _
    rw [← total_mul]
    refine total_congr fun y _ => ?_
    rw [Nat.mul_comm]
    exact (total_mul S (same v x) (same v x y)).symm
  rw [total_congr fun v _ => h v, total_swap]
  refine total_congr fun x _ => ?_
  rw [total_swap]
  exact total_congr fun y _ => total_swap _ _ _

/-- `p` of the directions in dimension `n` are flat along any given step. -/
def FlatCount (n p : Nat) : Prop :=
  ∀ d : Point n, (∃ i, d i ≠ 0) → total (directions n) (fun v => if dot v d = 0 then 1 else 0) = p

theorem flatCount_of_check {n p : Nat}
    (h : ∀ d ∈ allPoints n, (∃ i, d i ≠ 0) →
      total (directions n) (fun v => if dot v d = 0 then 1 else 0) = p) : FlatCount n p :=
  fun d => h d (mem_allPoints d)

theorem flat2 : FlatCount 2 1 := flatCount_of_check (by decide +kernel)
theorem flat3 : FlatCount 3 4 := flatCount_of_check (by decide +kernel)
theorem flat4 : FlatCount 4 13 := flatCount_of_check (by decide +kernel)

theorem sees2 : ∀ v ∈ directions 2, ∃ j, v j ≠ 0 := by decide +kernel
theorem sees3 : ∀ v ∈ directions 3, ∃ j, v j ≠ 0 := by decide +kernel
theorem sees4 : ∀ v ∈ directions 4, ∃ j, v j ≠ 0 := by decide +kernel

theorem ne_iff {n : Nat} {x y : Point n} : y ≠ x ↔ ∃ i, y i - x i ≠ 0 := by
  have key : ∀ a b : Fin 3, a - b = 0 ↔ a = b := by decide
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    exact h (funext fun i => (key _ _).mp (Classical.byContradiction fun hi => none ⟨i, hi⟩))
  · rintro ⟨i, hi⟩ rfl
    exact hi ((key _ _).mpr rfl)

theorem same_eq {n : Nat} (v x y : Point n) :
    same v x y = if dot v (fun i => y i - x i) = 0 then 1 else 0 := by
  unfold same
  rw [dot_sub]
  generalize dot v y = a
  generalize dot v x = b
  revert a b; decide

theorem shared_self {n : Nat} (x : Point n) : shared x x = (directions n).length := by
  simp [shared, same, total_const]

theorem shared_ne {n p : Nat} (flat : FlatCount n p) {x y : Point n} (h : y ≠ x) :
    shared x y = p := by
  unfold shared
  rw [total_congr fun v _ => same_eq v x y]
  exact flat _ (ne_iff.mp h)

/-- Three points that are not on a line. Of the four steps `d`, `e`, `d + e` and `d - e`, a direction
is flat along all four or along exactly one. That turns a count of triples into four counts of
pairs. -/
theorem shared3_ne {n p : Nat} (flat : FlatCount n p) {x y z : Point n} (hy : y ≠ x) (hz : z ≠ x)
    (hzy : z ≠ y) (hline : ¬ IsLine x y z) :
    (directions n).length + 3 * shared3 x y z = 4 * p := by
  have key4 : ∀ a b : Fin 3,
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a + b = 0 then 1 else 0) +
        (if b - a = 0 then 1 else 0) =
      1 + 3 * ((if a = 0 then 1 else 0) * (if b = 0 then 1 else 0)) := by decide
  have h1 := flat _ (ne_iff.mp hy)
  have h2 := flat _ (ne_iff.mp hz)
  have h3 := flat (fun i => (y i - x i) + (z i - x i)) (by
    apply Classical.byContradiction
    intro none
    refine hline ((isLine_iff _ _ _).mpr ⟨Ne.symm hy, fun i => ?_⟩)
    have key : ∀ a b c : Fin 3, (b - a) + (c - a) = 0 → a + b + c = 0 := by decide
    exact key _ _ _ (Classical.byContradiction fun hi => none ⟨i, hi⟩))
  have h4 := flat (fun i => (z i - x i) - (y i - x i)) (by
    obtain ⟨i, hi⟩ := ne_iff.mp hzy
    have key : ∀ a b c : Fin 3, c - b ≠ 0 → (c - a) - (b - a) ≠ 0 := by decide
    exact ⟨i, key _ _ _ hi⟩)
  have h3' : total (directions n) (fun v =>
      if dot v (fun i => y i - x i) + dot v (fun i => z i - x i) = 0 then 1 else 0) = p := by
    rw [← h3]
    exact total_congr fun v _ => by rw [dot_add v (fun i => y i - x i) (fun i => z i - x i)]
  have h4' : total (directions n) (fun v =>
      if dot v (fun i => z i - x i) - dot v (fun i => y i - x i) = 0 then 1 else 0) = p := by
    rw [← h4]
    exact total_congr fun v _ => by rw [dot_sub v (fun i => z i - x i) (fun i => y i - x i)]
  have both : shared3 x y z = total (directions n) fun v =>
      (if dot v (fun i => y i - x i) = 0 then 1 else 0) *
        (if dot v (fun i => z i - x i) = 0 then 1 else 0) :=
    total_congr fun v _ => by rw [same_eq, same_eq]
  have sum := total_congr (l := directions n) fun v _ =>
    key4 (dot v fun i => y i - x i) (dot v fun i => z i - x i)
  rw [total_add, total_add, total_add, h1, h2, h3', h4', total_add, total_const, total_mul,
    ← both] at sum
  omega

theorem shared_row {n p k : Nat} (flat : FlatCount n p) {S : List (Point n)} (hS : IsCapSet S k)
    {x : Point n} (hx : x ∈ S) :
    total S (fun y => shared x y) + p = (directions n).length + p * k := by
  have := total_one (f := fun y => shared x y) hS.distinct hx (shared_self x)
    fun y _ hy => shared_ne flat hy
  rwa [hS.length_eq] at this

/-! ## Dimension 1 -/

/-- Three different points in one dimension are the whole line. -/
theorem at_most_2 (S : List (Point 1)) (size : Nat) (h : IsCapSet S size) : size ≤ 2 := by
  apply Classical.byContradiction
  intro big
  have h3 := h.take (k := 3) (by omega)
  generalize S.take 3 = T at h3
  match T, h3 with
  | [x, y, z], h3 =>
    have hd := h3.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    have ne0 : ∀ a b : Point 1, a ≠ b → a 0 ≠ b 0 := fun a b hab e => hab (funext fun i => by
      have : i = 0 := Subsingleton.elim _ _
      rw [this, e])
    refine h3.no_line x (by simp) y (by simp) z (by simp) ((isLine_iff _ _ _).mpr
      ⟨hd.1.1, fun i => ?_⟩)
    have : i = 0 := Subsingleton.elim _ _
    subst this
    have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 := by decide
    exact key _ _ _ (ne0 _ _ hd.1.1) (ne0 _ _ hd.1.2) (ne0 _ _ hd.2.1)
  | [], h3 => exact absurd h3.length_eq (by simp)
  | [_], h3 => exact absurd h3.length_eq (by simp)
  | [_, _], h3 => exact absurd h3.length_eq (by simp)
  | _ :: _ :: _ :: _ :: _, h3 => exact absurd h3.length_eq (by simp)

/-! ## Dimensions 2 and 3: pairs are enough -/

/-- If `k` points had slices of at most `m`, the squares could not reach the total they must. -/
theorem no_room {n p m k q : Nat} (flat : FlatCount (n + 1) p)
    (sees : ∀ v ∈ directions (n + 1), ∃ j, v j ≠ 0)
    (below : ∀ (T : List (Point n)) (size : Nat), IsCapSet T size → size ≤ m)
    (most : ∀ a, a ≤ m → ∀ b, b ≤ m → ∀ c, c ≤ m → a + b + c = k → a * a + b * b + c * c ≤ q)
    (short : q * (directions (n + 1)).length + p * k <
      ((directions (n + 1)).length + p * k) * k)
    (S : List (Point (n + 1))) (h : IsCapSet S k) : False := by
  have upper : total (directions (n + 1)) (squares S) ≤ q * (directions (n + 1)).length := by
    refine total_le fun v hv => ?_
    obtain ⟨j, hj⟩ := sees v hv
    exact most _ (slice_le h below hj 0) _ (slice_le h below hj 1) _ (slice_le h below hj 2)
      ((slices_add S v).trans h.length_eq)
  have exact_total := total_congr fun x hx => shared_row flat h (x := x) hx
  rw [total_add, total_const, total_const, h.length_eq, ← total_squares] at exact_total
  omega

theorem at_most_4 (S : List (Point 2)) (size : Nat) (h : IsCapSet S size) : size ≤ 4 := by
  apply Classical.byContradiction
  intro big
  exact no_room (k := 5) (q := 9) flat2 sees2 at_most_2 (by decide +kernel) (by decide +kernel) _
    (h.take (by omega))

theorem at_most_9 (S : List (Point 3)) (size : Nat) (h : IsCapSet S size) : size ≤ 9 := by
  apply Classical.byContradiction
  intro big
  exact no_room (k := 10) (q := 36) flat3 sees3 at_most_4 (by decide +kernel) (by decide +kernel) _
    (h.take (by omega))

/-! ## Dimension 4: pairs and triples -/

/-- Every way to split 21 points into slices of at most 9. The first part is an equality only for
7+7+7 and 9+9+3, whose squares are 147 and 171: both leave 3 when divided by 24. -/
theorem splits_of_21 : ∀ a, a ≤ 9 → ∀ b, b ≤ 9 → ∀ c, c ≤ 9 → a + b + c = 21 →
    19 * (a * a + b * b + c * c) ≤ a * a * a + b * b * b + c * c * c + 1764 ∧
    (19 * (a * a + b * b + c * c) = a * a * a + b * b * b + c * c * c + 1764 →
      (a * a + b * b + c * c) % 24 = 3) := by decide +kernel

/-- If no entry is over and the totals agree, every entry agrees, so the remainders add up. -/
theorem remainders {α : Type} (l : List α) (q c : α → Nat)
    (h : ∀ v ∈ l, 19 * q v ≤ c v + 1764 ∧ (19 * q v = c v + 1764 → q v % 24 = 3)) :
    19 * total l q ≤ total l c + 1764 * l.length ∧
    (19 * total l q = total l c + 1764 * l.length → total l q % 24 = 3 * l.length % 24) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun v hv => h v (by simp [hv])
    simp only [total, List.length_cons]
    refine ⟨by omega, fun e => ?_⟩
    have := h1.2 (by omega)
    have := h2.2 (by omega)
    omega

theorem no_21 (S : List (Point 4)) (h : IsCapSet S 21) : False := by
  have dirs : (directions 4).length = 40 := by decide +kernel
  have pairs : total (directions 4) (squares S) = 6300 := by
    have := total_congr fun x hx => shared_row flat4 h (x := x) hx
    rw [total_add, total_const, total_const, h.length_eq, dirs, ← total_squares] at this
    omega
  have triples : total (directions 4) (cubes S) = 49140 := by
    have row : ∀ x ∈ S, total S (fun y => total S fun z => shared3 x y z) = 2340 := by
      intro x hx
      have at_x : total S (fun z => shared3 x x z) = 300 := by
        have e : ∀ z, shared3 x x z = shared x z := fun z =>
          total_congr fun v _ => by simp [same]
        rw [total_congr fun z _ => e z]
        exact Nat.add_right_cancel ((shared_row flat4 h hx).trans (by rw [dirs]))
      have off_x : ∀ y ∈ S, y ≠ x → total S (fun z => shared3 x y z) = 102 := by
        intro y hy hyx
        have hx' : shared3 x y x = 13 := by
          rw [← shared_ne flat4 hyx]
          exact total_congr fun v _ => by simp [same]
        have hy' : shared3 x y y = 13 := by
          rw [← shared_ne flat4 hyx]
          exact total_congr fun v _ => by unfold same; split <;> rfl
        have := total_two (f := fun z => shared3 x y z) h.distinct hx hy (Ne.symm hyx) hx' hy'
          (B := 4) fun z hz hzx hzy => by
            have := shared3_ne flat4 hyx hzx hzy (h.no_line x hx y hy z hz)
            omega
        rw [h.length_eq] at this
        omega
      have := total_one (f := fun y => total S fun z => shared3 x y z) h.distinct hx at_x off_x
      rw [h.length_eq] at this
      omega
    rw [total_cubes, total_congr row, total_const, h.length_eq]
  have each : ∀ v ∈ directions 4, 19 * squares S v ≤ cubes S v + 1764 ∧
      (19 * squares S v = cubes S v + 1764 → squares S v % 24 = 3) := by
    intro v hv
    obtain ⟨j, hj⟩ := sees4 v hv
    exact splits_of_21 _ (slice_le h at_most_9 hj 0) _ (slice_le h at_most_9 hj 1) _
      (slice_le h at_most_9 hj 2) ((slices_add S v).trans h.length_eq)
  have := (remainders _ _ _ each).2 (by rw [pairs, triples, dirs])
  rw [pairs, dirs] at this
  omega

theorem at_most_20 (S : List (Point 4)) (size : Nat) (h : IsCapSet S size) : size ≤ 20 := by
  apply Classical.byContradiction
  intro big
  exact no_21 _ (h.take (by omega))

/-! ## The results -/

/-- `m` is the size of the largest cap set in dimension `n`: one exists, and none is larger. -/
def IsMaximum (n m : Nat) : Prop :=
  (∃ S : List (Point n), IsCapSet S m) ∧
    ∀ (S : List (Point n)) (size : Nat), IsCapSet S size → size ≤ m

theorem maximum_1 : IsMaximum 1 2 := ⟨⟨_, capSet_1_2⟩, at_most_2⟩
theorem maximum_2 : IsMaximum 2 4 := ⟨⟨_, capSet_2_4⟩, at_most_4⟩
theorem maximum_3 : IsMaximum 3 9 := ⟨⟨_, capSet_3_9⟩, at_most_9⟩
theorem maximum_4 : IsMaximum 4 20 := ⟨⟨_, capSet_4_20⟩, at_most_20⟩

#print axioms maximum_1
#print axioms maximum_2
#print axioms maximum_3
#print axioms maximum_4

end CapSet
