import EKEX.Numbers.Inverters
import EKEX.Masks
import EKEX.Run.HybridRules

/-! # What a certificate for one round says, and why that is enough -/

noncomputable section
namespace EKEX.Numbers
open Geometry Masks
variable {G : GateSet} {scale T : ℝ} {k N h j q : ℕ}

def forgets (j D : ℕ) : ℚ := 1.1 * (1 + 1.2 / 6 ^ (j - 2)) / 37 ^ D

@[push_cast] theorem cast_forgets (j D : ℕ) : (forgets j D : ℝ) = forgetting 37 j D := by rw [forgets, forgetting]; push_cast; rfl

/-- A layer: the gap is at most `y`, except on a share `root²` of the codes. The inverter needs the gap `t * y`. -/
structure Layer where
  use : Use
  marked : ℕ
  (root t y : ℚ)

/-- The layer holds for codes of length `N` and dimension `h` with `j` marked coordinates, with its share multiplied by `a` and its gap by
`b`. -/
def Layer.Holds (e : Layer) (N h j : ℕ) (a b : ℚ) : Prop :=
  let D := e.use.size.n + h - e.use.size.H - N
  let s := e.use.size.H - h - D
  (e.use.size.n = 2 * D + s + N ∧ e.use.size.H = h + D + s ∧ j ≤ e.marked ∧ 2 ≤ e.marked + s ∧ 365 ≤ h) ∧
    e.use.Affords (2 * D + s + e.marked) (e.t * (b * e.y)) ∧ 1e-6 ≤ e.root ∧ e.root ≤ 1 ∧ 0 < e.y ∧ 0 < e.t ∧ e.t ≤ 0.99 ∧
    3e-12 ≤ a * e.root ^ 2 ∧ forgets (e.marked + s) D ≤ 0.99 * e.use.β * (a * e.root ^ 2) * (1 - e.t ^ 2) ^ 2

instance (e : Layer) (N h j : ℕ) (a b : ℚ) : Decidable (e.Holds N h j a b) := by unfold Layer.Holds; infer_instance

theorem Layer.Holds.weak {e : Layer} {a b : ℚ} (holds : e.Holds N h j a b) (room : Room G scale T (k + 1)) :
    (observers G).Weak 37 T N h j (a * e.root ^ 2) (b * e.y * scale) ∧ (0 : ℝ) < e.root ∧ (e.root : ℝ) ≤ 1 ∧ (0 : ℝ) < e.y ∧
      (1 / 2 ^ 60 : ℝ) ≤ a * e.root ^ 2 := by
  dsimp only [Layer.Holds] at holds
  generalize e.use.size.n + h - e.use.size.H - N = D at holds
  generalize e.use.size.H - h - D = s at holds
  obtain ⟨sizes, affords, numbers⟩ := holds
  have inverter := affords.refutes room.next
  have sizes' := e.use.size.valid.2.2
  have few := affords.2.1
  rw [sizes.1, sizes.2.1] at inverter
  to_real numbers
  obtain ⟨root0, root1, y0, t0, t1, common, enough⟩ := numbers
  have θ1 := pow_le_pow_left₀ t0.le t1 2
  refine ⟨fun I _ A f o o' hI hA => ?_, by linarith only [root0], root1, y0, by linarith only [common]⟩
  exact weak_of_refutes (θ := e.t ^ 2) inverter (by omega) (by positivity) (by linarith only [θ1]) (by nlinarith only [θ1, common])
    e.use.β_large enough (le_of_eq (by push_cast; ring)) I A f o o' hI (hA.trans sizes.2.2.1)

/-- Layer after layer, from the root of the uncontrolled share and the price so far. -/
def stack (start : ℚ × ℚ) (layers : List Layer) : ℚ × ℚ := layers.foldl (fun x e => (e.root, x.2 + x.1 * e.y)) start

theorem layers_stack {P : ℝ → ℝ → Prop} {q₀ q : ℝ} {x : ℚ × ℚ} {layers : List Layer} (pos : 0 ≤ scale)
    (each : ∀ e ∈ layers, P (e.root ^ 2) (e.y * scale) ∧ (0 : ℝ) < e.root ∧ (e.root : ℝ) ≤ 1 ∧ (0 : ℝ) < e.y)
    (below : Layers P q₀ q (x.2 * scale)) (root : (0 : ℝ) ≤ x.1) (le : q ≤ x.1 ^ 2) :
    ∃ q : ℝ, q ≤ (stack x layers).1 ^ 2 ∧ Layers P q₀ q ((stack x layers).2 * scale) := by
  induction layers generalizing q x with
  | nil => exact ⟨q, le, below⟩
  | cons e layers ih =>
    obtain ⟨⟨holds, root0, root1, y0⟩, later⟩ := List.forall_mem_cons.1 each
    refine ih (x := (e.root, x.2 + x.1 * e.y)) later ?_ root0.le le_rfl
    convert below.layer holds (sq_nonneg _) (pow_le_one₀ root0.le root1) (by positivity) root le using 1
    push_cast; ring

theorem weaken {O : Observers} {τ τ' ε ε' : ℝ} {j' : ℕ} (hard : O.Unmatchable 37 T N h j q τ ε) (few : j' ≤ j) (hτ : τ ≤ τ')
    (hε : ε ≤ ε') : O.Unmatchable 37 T N h j' q τ' ε' :=
  ⟨hard.1.trans hτ, hard.2.1.trans hε, fun I _ A f o o' pair ρ hI hA d ho ho' ne marked reads bound =>
    (hard.2.2 I A f o o' pair ρ hI (hA.trans few) d ho ho' ne marked reads bound).trans
      (add_le_add (mul_le_mul_of_nonneg_right hτ (by linarith only [(abs_nonneg _).trans (bound ⊥)])) hε)⟩

/-- The numbers of `Masks.smallIfMixed`. -/
structure Core where
  use : Use
  (n ω t m : ℚ)
  d : ℕ
  k : ℚ
  quantile : Layer

def Core.Holds (x : Core) (layers : List Layer) (u c h : ℕ) (l : ℚ) : Prop :=
  (x.use.size.n = u + c ∧ x.use.size.H = h + u ∧ 65 ≤ h ∧ 0 < x.d) ∧ DecaysFast c (c - h) x.d 130 ∧ x.use.Affords u (x.t * x.m) ∧
    x.quantile.Holds (1 + c) (h + 1) 2 1 1 ∧ (∀ e ∈ layers, e.Holds (1 + c) (h + 1) 2 (x.k ^ 2) (x.k / 2)) ∧
    (0 ≤ l ∧ 0 < x.n ∧ x.n ≤ 1 ∧ 0 < x.m ∧ 1 / 2 ^ 44 ≤ x.n * (1 - x.ω - x.t ^ 2)) ∧
    l + x.ω * x.n ≤ 0.99 * x.use.β * x.n * (1 - x.ω - x.t ^ 2) ^ 2 ∧ 1 / 2 ^ 60 ≤ x.ω ∧ x.ω ≤ 1 / 1000 ∧
    x.quantile.root ^ 2 ≤ 1.96 * (0.9998 * x.d / c) * x.ω ∧ x.k ^ 2 ≤ 1.74 * (0.9998 * x.d / c)

instance (x : Core) (layers : List Layer) (u c h : ℕ) (l : ℚ) : Decidable (x.Holds layers u c h l) := by
  unfold Core.Holds; infer_instance

def Core.bound (x : Core) (layers : List Layer) : ℚ × ℚ :=
  (2 * (x.n + (stack (0.354, 0) layers).1 ^ 2) + 1e-17, x.m + 2.001 * x.quantile.y / x.quantile.root + (stack (0.354, 0) layers).2)

theorem Core.Holds.small {x : Core} {layers : List Layer} {u c : ℕ} {l : ℚ} (holds : x.Holds layers u c h l) (room : Room G scale T (k + 3)) :
    ∃ τ : ℝ, τ + 1 / 2 ^ 60 ≤ (x.bound layers).1 ∧ SmallIfMixed 37 (observers G) T (u + c) (h + u) u l τ ((x.bound layers).2 * scale) := by
  obtain ⟨sizes, decays, affords, quantile, each, numbers⟩ := holds
  to_real numbers
  obtain ⟨⟨l0, n0, n1, m0, common⟩, enough, ω0, ω1, rare, rate⟩ := numbers
  have inverter := affords.refutes room
  have sizes' := x.use.size.valid.2.2
  have eight := affords.1
  have pos := room.pos
  have d0 := sizes.2.2.2
  have c0 : 0 < c := by omega
  rw [sizes.1, sizes.2.1] at inverter
  obtain ⟨weak, root0, -, y0, q0⟩ := quantile.weak room.next.next
  simp only [Rat.cast_one, one_mul] at weak q0
  obtain ⟨q, le, stacked⟩ := layers_stack (P := BaseLayer 37 (observers G) T c h (0.9998 * x.d / c)) (q₀ := 1 / 8) (q := 1 / 8)
    (x := (0.354, 0)) (layers := layers) pos.le (fun e m => by
      obtain ⟨weak, root0, root1, y0, q0⟩ := (each e m).weak room.next.next
      push_cast at weak q0
      exact ⟨⟨_, _, weak, q0, mul_le_mul_of_nonneg_right rate (sq_nonneg _),
        le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right rate (sq_nonneg _))⟩, root0, root1, y0⟩)
    (by simpa using Layers.start) (by norm_num) (by norm_num)
  refine ⟨2 * (x.n + q) + 1 / 2 ^ 60, by rw [Core.bound]; push_cast; linarith only [le], ?_⟩
  convert smallIfMixed (m := x.m * scale) (θ := x.t ^ 2) (ε₁ := 2.001 * x.quantile.y / x.quantile.root * scale) (by omega) inverter l0 n0 n1
    (by positivity) common x.use.β_large enough (le_of_eq (by push_cast; ring)) decays.decays (by positivity) le_rfl weak ω0 ω1 q0 rare
    (by positivity) (by field_simp; norm_num) stacked using 1
  rw [Core.bound]; push_cast; ring

/-- A bound for the distinguishers with at most this many marked coordinates: by layers alone, or through the shortened code. -/
structure Argument where
  marked : ℕ
  core : Option Core
  layers : List Layer

def Argument.bound : Argument → ℚ × ℚ
  | ⟨_, none, layers⟩ => (2 * (stack (1, 0) layers).1 ^ 2, (stack (1, 0) layers).2)
  | ⟨_, some x, layers⟩ => x.bound layers

def Argument.Holds (N h q : ℕ) : Argument → Prop
  | ⟨j, none, layers⟩ => ∀ e ∈ layers, e.Holds N h j 1 1
  | ⟨j, some x, layers⟩ =>
    let s := x.use.size.n - N
    (9 ≤ j ∧ j + 65 ≤ h ∧ 2 * h ≤ N ∧ s + N ≤ 2 ^ 14) ∧
      (s ≠ 0 ∧ 2 * (h + s) + j + 10 ≤ N ∧ x.Holds layers (s + j) (N - j) (h - j) (1.22 * 0.066 ^ (s % 2) / 37 ^ (s / 2 * 2)) ∨
        2 * h = N ∧ x.Holds layers j (N - j) (h - j) 0 ∨ 2 * q + 2 ≤ j ∧ x.Holds layers j (N - j) (h - j) (forgets (j - 2 * q) q))

instance (N h q : ℕ) : ∀ a : Argument, Decidable (a.Holds N h q)
  | ⟨_, none, _⟩ | ⟨_, some _, _⟩ => by unfold Argument.Holds; infer_instance

theorem weak_layers {layers : List Layer} {b : ℚ} (each : ∀ e ∈ layers, e.Holds N h j 1 b) (b0 : (0 : ℝ) ≤ b) (room : Room G scale T (k + 1)) :
    ∃ q : ℝ, q ≤ (stack (1, 0) layers).1 ^ 2 ∧ Layers ((observers G).Weak 37 T N h j) 1 q ((stack (1, 0) layers).2 * (b * scale)) :=
  layers_stack (q := 1) (mul_nonneg b0 room.pos.le) (fun e m => by
    obtain ⟨weak, root0, root1, y0, -⟩ := (each e m).weak room
    rw [Rat.cast_one, one_mul, mul_assoc, mul_left_comm] at weak
    exact ⟨weak, root0, root1, y0⟩) (by simpa using Layers.start) (by norm_num) (by norm_num)

theorem Argument.Holds.unmatchable {a : Argument} (holds : a.Holds N h q) (room : Room G scale T (k + 4)) :
    (observers G).Unmatchable 37 T N h a.marked q a.bound.1 (a.bound.2 * scale) := by
  obtain ⟨j, _ | x, layers⟩ := a
  · obtain ⟨share, le, stacked⟩ := weak_layers holds (by norm_num) room
    exact weaken (Observers.unmatchable_of_layers q stacked) le_rfl (by rw [Argument.bound]; push_cast; linarith only [le])
      (by simp [Argument.bound])
  dsimp only [Argument.Holds] at holds
  generalize x.use.size.n - N = s at holds
  obtain ⟨sizes, ⟨-, spare, holds⟩ | ⟨half, holds⟩ | ⟨paired, holds⟩⟩ := holds
  · obtain ⟨τ, le, small⟩ := holds.small room.next
    rw [show s + j + (N - j) = s + N by omega, show h - j + (s + j) = h + s by omega] at small
    push_cast at small
    exact weaken (SmallIfMixed.of_shortened small (by omega)) le_rfl le le_rfl
  all_goals
    obtain ⟨τ, le, small⟩ := holds.small room
    rw [show j + (N - j) = N by omega, show h - j + j = h by omega] at small
    push_cast at small
    refine weaken (τ := τ) ?_ le_rfl ((le_add_of_nonneg_right (by positivity)).trans le) le_rfl
  exacts [small.of_selfDual half (by omega), small.of_sums (by omega)]

/-- The bound of the first argument that covers `j` marked coordinates. -/
def boundAt (arguments : List Argument) (j : ℕ) : ℚ × ℚ := (arguments.find? (j ≤ ·.marked)).elim 0 Argument.bound

def Covers (arguments : List Argument) (N h q m : ℕ) : Prop := (∀ a ∈ arguments, a.Holds N h q) ∧ ∃ a ∈ arguments, m + 3 ≤ a.marked

instance (arguments : List Argument) (N h q m : ℕ) : Decidable (Covers arguments N h q m) := inferInstanceAs (Decidable (_ ∧ _))

theorem Covers.unmatchable {arguments : List Argument} {m : ℕ} (covers : Covers arguments N h q m) (room : Room G scale T (k + 4))
    (few : j < m + 4) : (observers G).Unmatchable 37 T N h j q (boundAt arguments j).1 ((boundAt arguments j).2 * scale) := by
  obtain ⟨all, last, mem, enough⟩ := covers
  rw [boundAt]
  cases found : arguments.find? (j ≤ ·.marked) with
  | none => exact absurd (decide_eq_true (by omega)) (List.find?_eq_none.1 found last mem)
  | some a => exact weaken ((all a (List.mem_of_find?_eq_some found)).unmatchable room) (by simpa using List.find?_some found) le_rfl le_rfl

def NegationHolds (arguments : List Argument) (N h m q : ℕ) (bound : ℚ × ℚ) : Prop :=
  N ≤ 2 ^ 14 ∧ Covers arguments N h q m ∧
    2 * ∑ i ∈ Finset.range 4, (boundAt arguments (m + i)).1 + 4 * (boundAt arguments m).1 ≤ bound.1 ∧
    2 * ∑ i ∈ Finset.range 4, (boundAt arguments (m + i)).2 + 4 * (boundAt arguments m).2 ≤ bound.2

def OriginHolds (arguments : List Argument) (walk : List Layer) (N h : ℕ) (bound : ℚ × ℚ) : Prop :=
  (100 ≤ h ∧ 2 * h ≤ N ∧ N ≤ 2 ^ 13) ∧ Covers arguments N h 0 0 ∧
    (∀ e ∈ walk, e.Holds (2 + N) (h + 1) 1 1 (1 / (8 * ((N - h + 6) / 7) + 256 : ℕ))) ∧
    ∑ i ∈ Finset.range 4, (boundAt arguments i).1 + (11.4 * (stack (1, 0) walk).1 ^ 2 + 8e-7) ≤ bound.1 ∧
    ∑ i ∈ Finset.range 4, (boundAt arguments i).2 + (stack (1, 0) walk).2 ≤ bound.2

instance (a N h m q b) : Decidable (NegationHolds a N h m q b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a w N h b) : Decidable (OriginHolds a w N h b) := inferInstanceAs (Decidable (_ ∧ _))

theorem NegationHolds.hides {arguments : List Argument} {m : ℕ} {bound : ℚ × ℚ} (holds : NegationHolds arguments N h m q bound)
    (room : Room G scale T 9) : (observers G).HidesNegation 37 T bound.1 (bound.2 * scale) N h (m + 4) q := by
  obtain ⟨short, covers, sums⟩ := holds
  to_real sums
  have room' : Room G scale (T + 5 * overhead) 4 := by convert room.next.next.next.next.next using 1; ring
  refine fun I _ A S pair hI hA sub four marked => Run.weaken
    (hidesNegation short (fun i lt => covers.unmatchable (j := m + i) room' (by omega)) I A S pair hI hA sub four marked) le_rfl sums.1 ?_
  rw [← Finset.sum_mul, add_zero]
  linarith only [mul_le_mul_of_nonneg_right sums.2 room.pos.le]

theorem OriginHolds.hides {arguments : List Argument} {walk : List Layer} {bound : ℚ × ℚ} (holds : OriginHolds arguments walk N h bound)
    (room : Room G scale T 9) : (observers G).HidesOrigin 37 T bound.1 (bound.2 * scale) N h 4 := by
  obtain ⟨sizes, covers, each, sums⟩ := holds
  to_real sums
  obtain ⟨share, le, stacked⟩ := weak_layers each (by positivity) room.next.next.next
  refine fun I _ A hI hA => Run.weaken (hidesOrigin (k := (N - h + 6) / 7) (m := 4) (by omega)
    (fun i lt => covers.unmatchable (j := i) room.next (by omega)) stacked I A hI hA) le_rfl (by linarith only [sums.1, le])
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right sums.2 room.pos.le))
  rw [← Finset.sum_mul]; push_cast; field_simp

/-- The certificate for Bob's mask in one round and Alice's mask in the next. -/
structure Round where
  number : ℕ
  (bob alice : List Argument)
  walk : List Layer
  (negation origin : ℚ × ℚ)
  valid : let S := eKEX.schedule
    NegationHolds bob (S.length number + S.added number) (S.hullDim number + S.added number) (S.added number + S.setAside number)
      (min (S.pairs number) ((S.added number - S.joined number - S.punctured number) / 2)) negation ∧
    OriginHolds alice walk (S.length (number + 1)) (S.hullDim (number + 1)) origin

end EKEX.Numbers
