import RangeAvoidance.Proximity.Halving
import RangeAvoidance.Layers.Definitions

/-!
# The proximity test

At the bottom of the recursion a claim concerns one variable, and says that some entries at a position and at one of its
neighbours lie on a line. The test chooses a position and checks all these claims there (Procedure 10.5 follows one random
path to one of them). The correct proof always passes, and a proof that passes nearly everywhere is nearly a codeword
(Lemma 10.6).
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

variable {F : Type} [Field F] [Algebra F2 F] {h : ℕ} {b : ℕ → F} {π : Frame h → Str h → F}

namespace Claim

/-- The direction of the variable of a claim. (There is none if the cube has dimension zero.) -/
def direction (ν : Claim h) : Option (Fin h) := if lt : ν.start < h then some ⟨ν.start, lt⟩ else none

/-- The entries `u` of the sixteen tables, at `a` and at its neighbour, lie on the line through two of them. -/
def OnLine (b : ℕ → F) (ν : Claim h) (a : Str h) (u : Frame h → Around h F) : Prop :=
  ∀ s z j, j = none ∨ j = ν.direction →
    u (ν.frame s z) j = u (ν.frame false 0) none + (u (ν.frame false 0) none + u (ν.frame false 0) ν.direction) *
      ((vanishing b ν.start).eval (b ν.start))⁻¹ *
      ((ν.coset s z).value b ν.start (neighbour a j) + (ν.coset false 0).value b ν.start (neighbour a none))

end Claim

/-- The test at the position `a`, given the entries `u` of all tables around it. -/
def ProximityTest (b : ℕ → F) (a : Str h) (u : Frame h → Around h F) : Prop := ∀ ν ∈ Claim.leaves h, ν.OnLine b a u

/-! ## Soundness -/

/-- A claim about one variable is exactly true if the test passes at either of its positions. -/
theorem Claim.holds_of_mem_leaves {ν : Claim h} (mem : ν ∈ leaves h) :
    ν.Holds b π (fun a => ¬ProximityTest b a fun Φ => around (π Φ) a) 1 := by
  intro a
  have short := len_le_one mem
  by_cases some : ∃ y : Str ν.len, ProximityTest b (fill a ν.start y) fun Φ => around (π Φ) (fill a ν.start y)
  swap
  · exact ⟨0, Nat.two_pow_pos _, fun s => (Law.pr_le_one ..).trans (by rw [one_mul, Law.pr_eq_one _ (not_exists.1 some)])⟩
  obtain ⟨y₀, pass⟩ := some
  have near (y : Str ν.len) : ∃ j, (j = none ∨ j = ν.direction) ∧ fill a ν.start y = neighbour (fill a ν.start y₀) j := by
    by_cases same : orZero y 0 = orZero y₀ 0
    · refine ⟨none, .inl rfl, funext fun t => ?_⟩
      by_cases inside : ν.start ≤ t.val ∧ t.val < ν.start + ν.len
      · simp [neighbour, fill, inside, show t.val - ν.start = 0 by omega, same]
      · simp [neighbour, fill, inside]
    · have pos : 0 < ν.len := by by_contra zero; exact same (by simp only [orZero, dite_eq_right zero])
      refine ⟨_, .inr rfl, funext fun t => ?_⟩
      have dir : ν.direction = Option.some t ↔ ν.start = t.val := by
        unfold direction; split <;> simp [Fin.ext_iff]; omega
      simp only [neighbour, fill, dir]
      by_cases eq : ν.start = t.val
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left eq, show t.val - ν.start = 0 by omega, F2.add_one_eq_of_ne same]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right eq, add_zero]
  generalize fill a ν.start y₀ = a₀ at pass near
  let u := around (π (ν.frame false 0)) a₀
  refine ⟨C (u none) + C ((u none + u ν.direction) * ((vanishing b ν.start).eval (b ν.start))⁻¹) *
    (X + C ((ν.coset false 0).value b ν.start (neighbour a₀ none))), ?_, fun s => ?_⟩
  · rw [natDegree_C_add]
    rcases Nat.eq_zero_or_pos ν.len with zero | pos
    · have dir : ν.direction = none := dite_eq_right (by have := (valid_of_mem_level mem).nonempty zero; omega)
      rw [dir, CharTwo.add_self_eq_zero, zero_mul, C_0, zero_mul]
      exact Nat.two_pow_pos _
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_add_C, natDegree_X]; exact Nat.one_lt_two_pow pos.ne')
  · refine (Law.pr_eq_zero _ fun v => not_not.2 ?_).trans_le (mul_nonneg zero_le_one (Law.pr_nonneg ..))
    obtain ⟨j, hj, eq⟩ := near v.1
    simp only [eq, eval_add, eval_mul, eval_C, eval_X]
    exact pass ν mem s v.2 j hj

/-- Each level of the recursion loses a factor 32. -/
theorem Claim.holds_root (hb : Independent b (h + 3)) {Bad : Str h → Prop} {C : ℝ} (pos : 0 ≤ C) {d : ℕ}
    (below : ∀ ν ∈ level h d, ν.Holds b π Bad C) : (root h).Holds b π Bad (32 ^ d * C) := by
  induction d generalizing C with
  | zero => rw [pow_zero, one_mul]; exact below _ (List.mem_singleton.2 rfl)
  | succ d ih =>
    rw [pow_succ, mul_assoc]
    refine ih (by positivity) fun ν mem => ?_
    have child (μ) (hμ : μ ∈ ν.children) := below μ (mem_level_succ.2 ⟨ν, mem, hμ⟩)
    unfold children at child
    split at child
    · intro a
      obtain ⟨p, deg, near⟩ := child ν (List.mem_singleton.2 rfl) a
      exact ⟨p, deg, fun s => (near s).trans (mul_le_mul_of_nonneg_right (by linarith) (Law.pr_nonneg ..))⟩
    · exact holds_of_rows_columns (k₁ := ν.len / 2) (k₂ := ν.len - ν.len / 2) hb (valid_of_mem_level mem) (by omega)
        (fun s z => child _ (List.mem_map.2 ⟨(some s, z), mem_allOf _, rfl⟩))
        fun z => child _ (List.mem_map.2 ⟨(none, z), mem_allOf _, rfl⟩)

/-- The tables of the root are the codeword, coset by coset. -/
theorem Claim.value_root (s : Bool) (z : Str 3) (t : ℕ) (a : Str h) :
    ((root h).coset s z).value b t a = (vanishing b t).eval (point b (Fin.append a z)) := by
  simp only [Placement.value, coset, root, Nat.zero_add, Placement.place_shift_plain]

theorem Claim.arguments_root (s : Bool) (z : Str 3) (a : Str h) :
    Frame.arguments b ((root h).frame s z) a = fun t => (vanishing b t.val).eval (point b (Fin.append a z)) :=
  funext fun t => by rw [Frame.arguments, frame, ite_eq_left (by simp [root]), value_root]

/-- **Lemma 10.6(b).** The tables of the root differ from one polynomial of degree less than `2 ^ h` at most `poly(h)` times
as often as the test fails. -/
theorem proximity_sound (hb : Independent b (h + 3)) (π : Frame h → Str h → F) : ∃ p : F[X], p.natDegree < 2 ^ h ∧
    ((unif (Str h)).pr fun a => ∃ z, π ((Claim.root h).frame false z) a ≠ p.eval (point b (Fin.append a z))) ≤
      8 * 32 ^ (h.log2 + 1) * (unif (Str h)).pr fun a => ¬ProximityTest b a fun Φ => around (π Φ) a := by
  obtain ⟨p, deg, near⟩ := Claim.holds_root (π := π) hb zero_le_one (fun _ => Claim.holds_of_mem_leaves) 0
  have whole (y : Str h) : fill (0 : Str h) 0 y = y := funext fun t => by simp [fill, orZero]
  have near : ((unif (Str h × Str 3)).pr fun u => π ((Claim.root h).frame false u.2) (fill 0 0 u.1) ≠
      p.eval (((Claim.root h).coset false u.2).value b 0 (fill 0 0 u.1))) ≤ 32 ^ (h.log2 + 1) * 1 *
      (unif (Str h)).pr fun y => ¬ProximityTest b (fill 0 0 y) fun Φ => around (π Φ) (fill 0 0 y) := near false
  simp only [whole, Claim.value_root, eval_vanishing_zero] at near
  exact ⟨p, deg, (pr_some_coset fun u : Str h × Str 3 =>
    π ((Claim.root h).frame false u.2) u.1 ≠ p.eval (point b (Fin.append u.1 u.2))).trans (by linarith)⟩

/-! ## Completeness -/

omit [Algebra F2 F] in
/-- A multilinear polynomial is a line in each variable. -/
theorem exists_line (M : Str h → F) (y : Fin h → F) (i : ℕ) :
    ∃ c d, ∀ x, multilinear M (fun t => if t.val = i then x else y t) = c + d * x := by
  by_cases lt : i < h
  swap
  · exact ⟨multilinear M y, 0, fun x => by simp [fun t : Fin h => show t.val ≠ i by omega]⟩
  let rest (m : Str h) : F := M m * ∏ t ∈ Finset.univ.erase ⟨i, lt⟩, if m t = 1 then y t else 1
  refine ⟨∑ m : Str h, if m ⟨i, lt⟩ = 1 then 0 else rest m, ∑ m : Str h, if m ⟨i, lt⟩ = 1 then rest m else 0, fun x => ?_⟩
  rw [multilinear, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨i, lt⟩), Finset.prod_congr rfl
    (g := fun t => if m t = 1 then y t else 1) fun t ht => by rw [ite_eq_right (Fin.val_ne_of_ne (Finset.ne_of_mem_erase ht))],
    ite_eq_left rfl]
  split <;> simp only [rest] <;> ring

/-- **Lemma 10.6(a).** The values of a multilinear polynomial pass the test everywhere. -/
theorem proximity_complete (hb : Independent b (h + 3)) (M : Str h → F) (a : Str h) :
    ProximityTest b a fun Φ => around (fun a => multilinear M (Frame.arguments b Φ a)) a := by
  intro ν mem
  have short := Claim.len_le_one mem
  obtain ⟨fits, nonempty, inner, outer⟩ := Claim.valid_of_mem_level mem
  obtain ⟨c, d, line⟩ := exists_line M (Frame.arguments b ν.outer a) ν.start
  -- All the entries that are read differ only in the variable of the claim.
  have entry (s z j) (hj : j = none ∨ j = ν.direction) : multilinear M (Frame.arguments b (ν.frame s z) (neighbour a j)) =
      c + d * (ν.coset s z).value b ν.start (neighbour a j) := by
    rw [← line]
    refine congrArg _ (funext fun t => ?_)
    simp only [Frame.arguments, Claim.frame]
    by_cases eq : t.val = ν.start
    · rw [ite_eq_left (by omega), ite_eq_left eq, eq]
    rw [ite_eq_right (by omega), ite_eq_right eq]
    refine Placement.value_congr fun k le kept => ?_
    have ne : ν.start ≠ k.val := by have := outer t; omega
    have : j ≠ some k := by rcases hj with rfl | rfl <;> simp [Claim.direction, Fin.ext_iff, ne]
    rw [neighbour, ite_eq_right this, add_zero]
  intro s z j hj
  rcases Nat.eq_zero_or_pos h with rfl | pos
  · have const (Φ a) : multilinear M (Frame.arguments b Φ a) = multilinear M Fin.elim0 := congrArg _ (funext fun t => t.elim0)
    simp only [around, const, CharTwo.add_self_eq_zero, zero_mul, add_zero]
  have lt : ν.start < h := by omega
  have edge : (ν.coset false 0).value b ν.start (neighbour a ν.direction) =
      (ν.coset false 0).value b ν.start (neighbour a none) + (vanishing b ν.start).eval (b ν.start) := by
    have kept : ν.start < (ν.coset false 0).1 := by have := inner false; change _ < (ν.inner false).1; omega
    rw [Placement.value, Placement.value, ← eval_vanishing_add, ← point_single (b := b) (n := h + 3) ⟨ν.start, by omega⟩,
      ← point_add]
    refine congrArg (fun x => eval (point b x) _) (funext fun t => ?_)
    simp only [Placement.place, Pi.add_apply, Pi.single_apply, orZero, neighbour, Claim.direction, dite_eq_left lt,
      Option.some.injEq, Fin.ext_iff]
    by_cases eq : ν.start = t.val
    · simp [← eq, kept, lt, add_right_comm]
    · simp [eq, Ne.symm eq]
  simp only [around]
  rw [entry s z j hj, entry _ _ _ (.inl rfl), entry _ _ _ (.inr rfl), edge]
  generalize (ν.coset false 0).value b ν.start (neighbour a none) = x₀
  have slope : c + d * x₀ + (c + d * (x₀ + (vanishing b ν.start).eval (b ν.start))) =
      d * (vanishing b ν.start).eval (b ν.start) := by linear_combination CharTwo.add_self_eq_zero (c + d * x₀)
  rw [slope, mul_inv_cancel_right₀ (hb.vanishing_ne_zero (by omega))]
  linear_combination -CharTwo.add_self_eq_zero (d * x₀)

end RangeAvoidance
