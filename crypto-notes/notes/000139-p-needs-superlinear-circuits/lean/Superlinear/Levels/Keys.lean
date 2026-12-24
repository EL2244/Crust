import Superlinear.Levels.Cells

/-! # From labels to sort keys (Definition 18.3 and Lemma 18.5)

A permutation is given to us by labels, which name the destinations. But a predictor for a butterfly wants to see, for
each layer, what that layer does to a fixed list of sort keys. The butterfly corrects one digit after another, so the
labels determine all its switches. To set the switches of a layer, we need the corresponding digit of each label at the
position that its item has reached by then.

Sending the labels through one layer at a time would take as many passes as there are digits. Instead we divide the
digits into `L` intervals, move the labels through a whole interval in one pass of the oracle, and treat each interval
recursively. A short interval needs only its own digits, and it goes to a low level of the oracle, at which short words
are cheap.

An address has `r` digits of `u` bits, and a key is a string `K`. Only the linear systems need `r > 1`. For `r = 1`,
`FindsKeys.one` does the whole job. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {K : Type} [Strings K] {N r u s n n' c c' κ w : ℕ}

/-! ## The way through a butterfly -/

/-- An address of `r` digits. -/
abbrev Address (r u : ℕ) : Type := Fin r → Word u

/-- The digit `s` of an address. -/
def digit (s : ℕ) (a : Address r u) : Word u := if h : s < r then a ⟨s, h⟩ else 0

/-- Where the item `i` with the label `α i` is after `s` layers, when its first `s` digits have been corrected. -/
def afterLayers (s : ℕ) (α : Address r u → Address r u) (i : Address r u) : Address r u :=
  fun t => if t.val < s then α i t else i t

/-- With the labels `α`, no two items collide after layer `s`, and this layer turns the list `keys` into `sorted`. -/
def Switched (s : ℕ) (α : Address r u → Address r u) (keys sorted : Address r u → K) : Prop :=
  Function.Bijective (afterLayers (s + 1) α) ∧ ∀ i, sorted (afterLayers (s + 1) α i) = keys (afterLayers s α i)

/-- The array `D` holds the labels for the interval of `n` digits from `s` on. That is, no two items collide after `s`
layers, and each finds these digits of its label in `D`, at the position that it has reached. -/
structure Carries (s : ℕ) (α : Address r u → Address r u) (D : Address r u → Address n u) : Prop where
  routed : Function.Bijective (afterLayers s α)
  digits : ∀ i t, D (afterLayers s α i) t = digit (s + t) (α i)

/-- Before the first layer, the labels are where they are needed. -/
theorem Carries.start (α : Address r u → Address r u) : Carries 0 α α :=
  ⟨Function.bijective_id, fun _ t => (dite_eq_left t.2).symm.trans (congrArg (digit · _) (Nat.zero_add _).symm)⟩

/-- The cells in which the `n` digits from `s` on vary. -/
def Cells.interval (inside : s + n ≤ r) : Cells (Address r u) (Address n u) where
  index a t := a ⟨s + t, by omega⟩
  move a x t := if h : s ≤ t.val ∧ t.val < s + n then x ⟨t - s, by omega⟩ else a t
  index_move a x := funext fun t => by simp
  move_index a := funext fun t => dite_eq_right_iff.2 fun h => congrArg a (Fin.ext (Nat.add_sub_cancel' h.1))
  move_move a x y := funext fun t => by
    by_cases h : s ≤ t.val ∧ t.val < s + n <;> simp only [h, dite_false, and_self, dite_true]

/-- Permuting within these cells, with the labels for the interval, takes the items through its `n` layers. -/
theorem Carries.goal_comp {α : Address r u → Address r u} {D : Address r u → Address n u} (carries : Carries s α D)
    (inside : s + n ≤ r) : (Cells.interval inside).goal D ∘ afterLayers s α = afterLayers (s + n) α := by
  funext i t
  show (if h : s ≤ t.val ∧ t.val < s + n then D (afterLayers s α i) ⟨t - s, by omega⟩ else afterLayers s α i t) = _
  split_ifs with h
  · simp [carries.digits, digit, afterLayers, Nat.add_sub_cancel' h.1, h.2]
  · exact if_congr (by omega) rfl rfl

/-- One pass of an oracle for `n` digits moves the words `X` through `n` layers at once, and rejects if items
collide. -/
theorem Permutes.through (P : Permutes O N (n * u) κ w) (ω : Type) [Strings ω] (inside : s + n ≤ r) (fits : len ω ≤ w) :
    ∃ F : (Address r u → Address n u) × (Address r u → ω) → (Address r u → ω) → ℝ,
      Runs O N F (κ * 2 ^ (r * u) * w) ∧ ∀ α D X Y, Carries s α D → F (D, X) Y =
        𝟙[Function.Bijective (afterLayers (s + n) α) ∧ ∀ i, Y (afterLayers (s + n) α i) = X (afterLayers s α i)] := by
  have size : Fintype.card (Address r u) = 2 ^ (r * u) := by rw [card_strings]; lengths
  have cells : Fintype.card (Address r u) = Fintype.card (Word (r * u - n * u)) * 2 ^ (n * u) := by
    rw [size, card_word, ← Nat.pow_add, Nat.sub_add_cancel (Nat.mul_le_mul_right u (by omega))]
  have pass := P.within (Cells.interval (u := u) inside) ω _ (by simp) cells (dvd_mul_right N _) le_rfl fits
  refine ⟨_, size ▸ pass, fun α D X Y carries => ?_⟩
  rw [← carries.goal_comp inside]
  exact ind_congr (and_congr (Function.Bijective.of_comp_iff _ carries.routed).symm carries.routed.2.forall)

/-! ## The recursion on intervals -/

/-- A program of cost `c` does the job for the interval of `n` layers from `s` on. It is given the labels `D` for this
interval and a list of keys for each layer. It applies each layer to its list, and rejects if items collide. -/
def FindsKeys (O : Oracle) (N r u : ℕ) (K : Type) [Strings K] (s n c : ℕ) : Prop :=
  ∃ F : (Address r u → Address n u) × (Fin n → Address r u → K) → (Fin n → Address r u → K) → ℝ, Runs O N F c ∧
    ∀ α D keys sorted, Carries s α D → F (D, keys) sorted = 𝟙[∀ t : Fin n, Switched (s + t) α (keys t) (sorted t)]

namespace FindsKeys

theorem le (h : FindsKeys O N r u K s n c) (le : c ≤ c') : FindsKeys O N r u K s n c' :=
  h.imp fun _ h => ⟨h.1.le le, h.2⟩

theorem zero : FindsKeys O N r u K s 0 2 :=
  ⟨_, (Runs.of_gates (Circ.snd Circ.id)).le (by simp), fun _ _ _ _ _ => ind_congr (by simp [funext_iff])⟩

/-- For a single layer, the oracle moves the keys themselves. -/
theorem one (P : Permutes O N u κ w) (inside : s + 1 ≤ r) (fits : len K ≤ w) :
    FindsKeys O N r u K s 1 (κ * 2 ^ (r * u) * w) := by
  obtain ⟨F, runs, value⟩ := Permutes.through (n := 1) (u := u) (by rwa [Nat.one_mul]) K inside fits
  have program := runs.substitute (s := 0)
    (f := fun x : (Address r u → Address 1 u) × (Fin 1 → Address r u → K) => (x.1, x.2 0))
    (g := fun y : Fin 1 → Address r u → K => y 0) (by gates) (by gates)
    fun _ _ same => funext (Fin.forall_fin_one.2 same)
  refine ⟨_, program, fun α D keys sorted carries => ?_⟩
  rw [Fin.forall_fin_one]
  exact value α D _ _ carries

/-- Two adjacent intervals make one. It takes one pass to move the digits of the second through the first. -/
theorem append (first : FindsKeys O N r u K s n c) (second : FindsKeys O N r u K (s + n) n' c')
    (P : Permutes O N (n * u) κ w) (inside : s + n ≤ r) (fits : n' * u ≤ w) :
    FindsKeys O N r u K s (n + n') (c + c' + κ * 2 ^ (r * u) * w + 3 * (2 ^ (r * u) * ((n + n') * len K)) + 2) := by
  obtain ⟨F₁, runs₁, value₁⟩ := first
  obtain ⟨F₂, runs₂, value₂⟩ := second
  obtain ⟨F, pass, passed⟩ := P.through (Address n' u) inside (by simpa using fits)
  -- `Fin.castAdd` picks the digits and keys of the first interval, and `Fin.natAdd` those of the second.
  have early := runs₁.pre (s := 0) fun x : (Address r u → Address (n + n') u) × (Fin (n + n') → Address r u → K) =>
    (fun p t => x.1 p (Fin.castAdd n' t), fun t => x.2 (Fin.castAdd n' t))
  have carry := pass.pre (s := 0) fun x : (Address r u → Address (n + n') u) × (Fin (n + n') → Address r u → K) =>
    (fun p t => x.1 p (Fin.castAdd n' t), fun p t => x.1 p (Fin.natAdd n t))
  have late := carry.bind (runs₂.pre (s := 0) fun z => (z.2, fun t => z.1.2 (Fin.natAdd n t)))
  have output : HasCirc (fun y : Fin (n + n') → Address r u → K =>
    (fun t => y (Fin.castAdd n' t), fun t => y (Fin.natAdd n t))) 0 := by gates
  have program := (early.pair late).substitute Circ.id output fun _ _ same =>
    funext (Fin.addCases (congrFun (Prod.mk.inj same).1) (congrFun (Prod.mk.inj same).2))
  refine ⟨_, program.le ?cost, fun α D keys sorted carries => ?_⟩ <;> clear program late carry early
  case cost =>
    simp only [len_fun, Fintype.card_fin, card_strings (Address r u), len_F2, mul_one]
    linarith
  -- The first program has the labels that it needs.
  have carries₁ : Carries s α fun p t => D p (Fin.castAdd n' t) := ⟨carries.routed, fun i t => carries.digits i _⟩
  rw [Fin.forall_fin_add, ind_and]
  simp only [value₁ α _ _ _ carries₁, passed α _ _ _ carries₁]
  -- If it accepts, the items get through its layers, and the pass gives the second program the labels that it needs.
  refine ind_mul_congr fun switched => ?_
  have routed : Function.Bijective (afterLayers (s + n) α) := by
    cases n
    exacts [carries.routed, (switched (Fin.last _)).1]
  have carries₂ :
      Carries (s + n) α fun p t => D (afterLayers s α (origin (afterLayers (s + n) α) p)) (Fin.natAdd n t) :=
    ⟨routed, fun i t => by simp only [origin_apply routed, carries.digits, Fin.val_natAdd, Nat.add_assoc]⟩
  refine (sum_moves_mul (afterLayers (s + n) α) _ _).trans ?_
  rw [ind_pos routed, one_mul, value₂ α _ _ _ carries₂]
  simp only [Fin.val_natAdd, Nat.add_assoc]

/-- Likewise `k` intervals of `n` digits make one, if all their digits fit into a word. Each costs nine passes more than
it did alone: one to carry the later digits, and eight to cover the copying of the output. -/
theorem several (each : ∀ s, s + n ≤ r → FindsKeys O N r u K s n c) (P : Permutes O N (n * u) κ w) (κ0 : 0 < κ)
    (w0 : 0 < w) (short : len K ≤ 2 * u) (k : ℕ) (fits : k * n * u ≤ w) (inside : s + k * n ≤ r) :
    FindsKeys O N r u K s (k * n) (k * (c + 9 * (κ * 2 ^ (r * u) * w)) + 2) := by
  induction k generalizing s with
  | zero => simpa only [Nat.zero_mul] using zero
  | succ k ih =>
    rw [Nat.succ_mul k n, Nat.add_comm (k * n)] at fits inside ⊢
    have fewer : k * n * u ≤ w := (Nat.mul_le_mul_right u (Nat.le_add_left _ _)).trans fits
    refine ((each s (by omega)).append (ih fewer (by omega)) P (by omega) fewer).le ?_
    have output : (n + k * n) * len K ≤ 2 * w := (Nat.mul_le_mul_left _ short).trans (by linarith)
    have data : 0 < 2 ^ (r * u) * w := by positivity
    linarith [Nat.mul_le_mul_left (2 ^ (r * u)) output, Nat.le_mul_of_pos_left (2 ^ (r * u) * w) κ0]

end FindsKeys

/-- **Lemma 18.5.** At each level `i ≤ j`, let the oracle permute along `L ^ i` digits, with words of `L ^ (i + 1)`
digits. Then an interval of `L ^ j` digits costs as much as `11 j + 1` passes at the top level. Each level of the
recursion has `L` times as many passes as the level above it, on words that are `L` times shorter. -/
theorem findsKeys {L : ℕ} (κ0 : 0 < κ) (u0 : 0 < u) (base : 2 ≤ L) (short : len K ≤ 2 * u) (j : ℕ)
    (P : ∀ i ≤ j, Permutes O N (L ^ i * u) κ (L ^ (i + 1) * u)) (s : ℕ) (inside : s + L ^ j ≤ r) :
    FindsKeys O N r u K s (L ^ j) ((11 * j + 1) * (κ * 2 ^ (r * u) * (L ^ (j + 1) * u))) := by
  induction j generalizing s with
  | zero =>
    have lowest : Permutes O N u κ (L * u) := by simpa using P 0 le_rfl
    exact (FindsKeys.one lowest inside (short.trans (by gcongr))).le (by simp)
  | succ j ih =>
    have subintervals := ih fun i below => P i (by omega)
    have all := FindsKeys.several (s := s) subintervals (P j (by omega)) κ0 (by positivity) short L
    rw [← Nat.pow_succ'] at all
    refine (all le_rfl inside).le ?_
    have pass : 0 < κ * 2 ^ (r * u) * (L ^ (j + 1) * u) := by positivity
    rw [Nat.pow_succ L (j + 1)]
    linarith [Nat.mul_pos (Nat.zero_lt_of_lt base) pass]

end Superlinear.Recursion
