import PolynomialFactoring.Algorithm.Family
import PolynomialFactoring.Algorithm.Counting

/-!
# The tuples of a family form an implicit set

A tuple `(x₀, …, xₛ₋₁)` has the key `x₀ + x₁ c + ⋯ + xₛ₋₁ cˢ⁻¹ + cˢ`, for the least `c` that makes all the keys
distinct. The power sums of the keys follow from those of the fibers by the binomial theorem. They give the polynomial
of the keys, and then the length and the entries of a tuple as polynomials in its key.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Lagrange Classical

section Keys

variable {K : Type} [Field K] {c : K} {u v : List K} {W : ℕ}

/-- The monic polynomial whose other coefficients are the entries of a tuple. -/
def tuplePolynomial : List K → K[X]
  | [] => 1
  | x :: u => C x + X * tuplePolynomial u

theorem coeff_tuplePolynomial (u : List K) (i : ℕ) : (tuplePolynomial u).coeff i = (u ++ [1]).getD i 0 := by
  induction u generalizing i with
  | nil => cases i <;> simp [tuplePolynomial, coeff_one]
  | cons x u ih => cases i <;> simp [tuplePolynomial, coeff_X_mul, coeff_C, ih]

theorem natDegree_tuplePolynomial (u : List K) : (tuplePolynomial u).natDegree = u.length :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun i lt => by
    rw [coeff_tuplePolynomial, List.getD_eq_default _ _ (by simpa using Nat.succ_le_of_lt lt)])
    (le_natDegree_of_ne_zero (by simp [coeff_tuplePolynomial]))

theorem tuplePolynomial_injective : (tuplePolynomial : List K → K[X]).Injective := fun u v eq =>
  List.ext_getElem (by rw [← natDegree_tuplePolynomial, eq, natDegree_tuplePolynomial]) fun i hu hv => by
    simpa [coeff_tuplePolynomial, List.getElem?_append_left, hu, hv] using congrArg (coeff · i) eq

/-- The key of a tuple, for the multiplier `c`. -/
def tupleKey (c : K) (u : List K) : K := (tuplePolynomial u).eval c

@[simp] theorem tupleKey_nil : tupleKey c [] = 1 := eval_one

@[simp] theorem tupleKey_cons (x : K) : tupleKey c (x :: u) = x + c * tupleKey c u := by
  simp [tupleKey, tuplePolynomial]

theorem tupleKey_append : tupleKey c (u ++ v) = tupleKey c u + c ^ u.length * (tupleKey c v - 1) := by
  induction u with
  | nil => simp
  | cons x u ih => rw [List.cons_append, tupleKey_cons, tupleKey_cons, ih, List.length_cons]; ring

theorem tupleKey_take (n : ℕ) : tupleKey c (u.take n) = ∑ i ∈ range n, c ^ i * u.getD i 0 + c ^ min n u.length := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    obtain _ | ⟨x, u⟩ := u
    · simp
    simp only [List.take_succ_cons, tupleKey_cons, ih, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
      List.length_cons, Nat.add_min_add_right, pow_succ', mul_assoc, ← mul_sum]
    ring

/-- The multiplier that makes the keys of the tuples of a family distinct. -/
def Family.multiplier (F : Family K) (W : ℕ) : K := (separator ((F.tuples W).image tuplePolynomial) : ℕ)

/-- The name of a tuple of the family. -/
def Family.key (F : Family K) (W : ℕ) : List K → K := tupleKey (F.multiplier W)

theorem Family.length_le_card {F : Family K} (h : u ∈ F.tuples W) : u.length ≤ #(F.tuples W) :=
  (card_range _).ge.trans <|
    card_le_card_of_injOn (u.take ·) (fun _ _ => mem_tuples_of_sublist h (List.take_sublist ..))
      fun i hi j hj eq => by have := congrArg List.length eq; simp at hi hj this; omega

theorem Family.card_points_le {F : Family K} (pos : 0 < W) : #F.points ≤ #(F.tuples W) :=
  card_le_card_of_injOn ([·]) (fun _ => singleton_mem_tuples pos) fun _ _ _ _ eq => by simpa using eq

theorem Family.separator_spec {F : Family K} (counts : CountsTo K (#(F.tuples W) ^ 3)) :
    separator ((F.tuples W).image tuplePolynomial) ≤ #(F.tuples W) ^ 3 ∧
      Set.InjOn (eval (F.multiplier W)) ((F.tuples W).image tuplePolynomial) :=
  PolynomialFactoring.separator_spec counts card_image_le
    (forall_mem_image.2 fun u hu => (natDegree_tuplePolynomial u).trans_le (length_le_card hu))

theorem Family.injOn_key {F : Family K} (counts : CountsTo K (#(F.tuples W) ^ 3)) : Set.InjOn (F.key W) (F.tuples W) :=
  fun _ hu _ hv eq =>
    tuplePolynomial_injective ((Family.separator_spec counts).2 (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) eq)

/-- A power sum of the keys of the `s`-tuples from `Ω`, each weighted by its entry at the place `r`, if it has one. -/
def wordSum (Ω : Finset K) (c : K) (r s j : ℕ) : K := ∑ u ∈ words Ω s, u.getD r 1 * tupleKey c u ^ j

/-- The binomial theorem gives these sums for longer tuples from those for shorter ones. -/
theorem wordSum_succ (Ω : Finset K) (c : K) (r s j : ℕ) : wordSum Ω c r (s + 1) j = ∑ k ∈ range (j + 1),
    wordSum Ω c r s k * ∑ x ∈ Ω, (if s = r then x else 1) * (c ^ s * (x + c - 1)) ^ (j - k) * (j.choose k : K) := by
  simp only [wordSum, sum_words_succ, sum_mul_sum]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨rfl, -⟩ := mem_words.1 hu
  have weight : (u ++ [x]).getD r 1 = u.getD r 1 * if u.length = r then x else 1 := by
    rcases lt_trichotomy r u.length with lt | rfl | lt
    · simp [List.getElem?_append_left lt, lt.ne']
    · simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ lt.le, ite_eq_right lt.ne, mul_one]
  rw [weight, tupleKey_append, tupleKey_cons, tupleKey_nil, mul_one, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  generalize (c ^ u.length * (x + c - 1)) ^ (j - k) = y
  ring

end Keys

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)]
  {F : ∀ a, Family (K a)} {W r s j : α → ℕ} {c : ∀ a, K a}

/-- A family is given by two polynomials, in a field that is large enough to name its tuples. -/
structure ImplicitFamily (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) : Prop where
  field : Effective e K
  width : PTime e W
  polynomial : PTime e fun a => vanishing (F a).points
  base : PTime e fun a => (F a).base
  pos : ∀ a, 0 < W a
  nonempty : ∀ a, (F a).points.Nonempty
  bound : ∃ N : α → ℕ, PTime e N ∧ (∀ a, CountsTo (K a) (N a ^ 3)) ∧ ∀ a, #((F a).tuples (W a)) ≤ N a

namespace ImplicitFamily

variable (h : ImplicitFamily e F W)
include h

theorem pull (ρ : α' → α) (hρ : PTree e' fun a => e (ρ a)) : ImplicitFamily e' (fun a => F (ρ a)) fun a => W (ρ a) :=
  let ⟨_, hN, counts, le⟩ := h.bound
  ⟨h.field.pull ρ hρ, h.width.pull ρ hρ, h.polynomial.pull ρ hρ, h.base.pull ρ hρ, fun _ => h.pos _,
    fun _ => h.nonempty _, _, hN.pull ρ hρ, fun _ => counts _, fun _ => le _⟩

theorem weaken : ImplicitFamily (ext e fun _ => ℕ) (fun p => F p.1) fun p => W p.1 := h.pull Sigma.fst ptree_ext

theorem large (a : α) : CountsTo (K a) (#((F a).tuples (W a)) ^ 3) :=
  let ⟨_, _, counts, le⟩ := h.bound
  (counts a).mono (Nat.pow_le_pow_left (le a) 3)

theorem counts (a : α) : CountsTo (K a) #((F a).tuples (W a)) := (h.large a).mono (Nat.le_self_pow (by omega) _)

theorem points : ImplicitSet e (fun a => (F a).points) fun _ x => x :=
  ⟨h.field, fun a => (h.counts a).mono (Family.card_points_le (h.pos a)), fun _ _ _ _ _ eq => eq, h.polynomial⟩

/-- The power sums of all the fibers at once, by filling in a table with the recurrence `wordSum_succ`. -/
theorem wordSums (hc : PTime e c) (hr : PTime e r) (hs : PTime e s) (hj : PTime e j) :
    ImplicitFun e (fun a => (F a).points) (fun _ x => x) fun a x =>
      wordSum ((F a).fiber x) (c a) (r a) (s a) (j a) := by
  refine ImplicitFun.induction (fun a s j x => wordSum ((F a).fiber x) (c a) (r a) s j) h.points hs hj
    (h.weaken.points.one.congr (by simp [wordSum, words])) fun {α' e'} ρ s j hρ hs hj ih => ?_
  have h' := (h.pull ρ hρ).weaken
  have hK := h'.field
  have hX := h'.points
  have hc := hX.const (hc.pull ρ hρ).weaken
  have base := hX.self.eval h'.base
  have binomial := hX.const (PTime.coeff hK
    (PTime.powPolynomial hK (PTime.addPolynomial hK (PTime.X hK) (PTime.onePolynomial hK)) hj.weaken) PTime.var)
  have weight := (hX.test (PDec.eq hs.weaken (hr.pull ρ hρ).weaken)).ite hX.self hX.one
  have power := ((hc.pow hs.weaken).mul ((hX.self.add hc).sub hX.one)).pow (hj.weaken.subNat PTime.var)
  refine (ImplicitFun.sum_range (h.pull ρ hρ).points hj.succ
    (ih.mul (((weight.mul power).mul binomial).fiberSum base base))).congr fun a x _ => ?_
  rw [wordSum_succ]
  refine sum_congr rfl fun k hk => ?_
  simp only [min_eq_left (Nat.le_of_lt_succ (mem_range.1 hk)), coeff_X_add_one_pow]
  rfl

/-- Adding them up over the fibers. -/
theorem weightedSums (hc : PTime e c) (hr : PTime e r) (hs : PTime e s) (hj : PTime e j) :
    PTime e fun a => ∑ u ∈ ((F a).tuples (W a)).filter (·.length = s a), u.getD (r a) 1 * tupleKey (c a) u ^ j a := by
  have base := h.points.self.eval h.base
  refine (PTime.ite (PDec.eq hs (.const 0)) (PTime.one h.field.mul) (PTime.ite (PDec.leNat hs h.width)
    ((base.fiberCard base).inv.mul (h.wordSums hc hr hs hj)).sum (PTime.zero h.field.add))).congr fun a => ?_
  split_ifs with zero le
  · obtain ⟨x, hx⟩ := h.nonempty a
    have nil : [] ∈ (F a).tuples (W a) := Family.mem_tuples.2 ⟨by simp, x, hx, by simp⟩
    simp [zero, sum_filter, nil]
  · exact Family.sum_tuples (by omega) le (fun x hx =>
      h.points.counts a _ (card_pos.2 ⟨x, Family.mem_fiber.2 ⟨hx, rfl⟩⟩) (card_filter_le ..)) _
  · exact sum_eq_zero fun u hu => absurd ((mem_filter.1 hu).2 ▸ Family.length_le (mem_filter.1 hu).1) le

/-- For any multiplier, the polynomial whose roots are the keys, with repetitions. -/
theorem keyPolynomial (hc : PTime e c) : PTime e fun a => nodal ((F a).tuples (W a)) (tupleKey (c a)) := by
  have sums : PTime (ext e fun _ => ℕ) fun p => ∑ u ∈ (F p.1).tuples (W p.1), tupleKey (c p.1) u ^ p.2 := by
    refine (PTime.sum (f := fun p s => ∑ u ∈ ((F p.1).tuples (W p.1)).filter (·.length = s),
      u.getD s 1 * tupleKey (c p.1) u ^ p.2) h.weaken.field.add h.weaken.width.succ.finsetRange
      (h.weaken.weaken.weightedSums hc.weaken.weaken PTime.var PTime.var PTime.var.weaken)).congr fun p => ?_
    rw [← sum_fiberwise_of_maps_to (g := List.length) fun u hu => mem_range.2 (Nat.lt_succ_of_le (Family.length_le hu))]
    exact sum_congr rfl fun s _ => sum_congr rfl fun u hu => by
      rw [List.getD_eq_default _ _ (mem_filter.1 hu).2.le, one_mul]
  refine ptime_nodal h.field h.counts ?_ sums
  obtain ⟨N, hN, counts, le⟩ := h.bound
  exact ptime_of_cast h.field hN (fun a => (counts a).mono (Nat.le_self_pow (by omega) _)) le
    ((sums.pull (fun a => ⟨a, 0⟩) (PTime.const 0).ptree_ext).congr (by simp))

/-- Counting its distinct roots finds the multiplier that makes the keys distinct. -/
theorem multiplier : PTime e fun a => (F a).multiplier (W a) := by
  have card : PTime e fun a => #((F a).tuples (W a)) :=
    (PTime.natDegree (h.keyPolynomial (PTime.zero h.field.add))).congr fun _ => natDegree_nodal.symm
  have hK := h.weaken.field
  refine PTime.natCast h.field.add h.field.mul (ptime_separator card (fun a => Family.separator_spec (h.large a)) ?_)
  have distinct := ptime_vanishing_image hK (h.weaken.keyPolynomial (PTime.natCast hK.add hK.mul PTime.var))
  exact (PTime.natDegree distinct).congr fun p => by rw [natDegree_vanishing, image_image]; rfl

/-- **The tuples of a family form an implicit set.** -/
theorem tuples : ImplicitSet e (fun a => (F a).tuples (W a)) fun a => (F a).key (W a) :=
  ⟨h.field, h.counts, fun a => Family.injOn_key (h.large a), h.keyPolynomial h.multiplier⟩

/-- The entry at the place `r` of the tuples of length `s`. For `r = s` this is the indicator of that length. -/
theorem entry_of_length (hr : PTime e r) (hs : PTime e s) :
    ImplicitFun e (fun a => (F a).tuples (W a)) (fun a => (F a).key (W a)) fun a u =>
      if u.length = s a then u.getD (r a) 1 else 0 :=
  h.tuples.of_moments <| (h.weaken.weightedSums h.weaken.multiplier hr.weaken hs.weaken PTime.var).congr fun p => by
    simp only [sum_filter, ite_mul, zero_mul, Family.key]

end ImplicitFamily

end PolynomialFactoring
