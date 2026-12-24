import MerklePuzzles.Cost.Parameters
import MerklePuzzles.Graphs.Paths.MinPlus
import MerklePuzzles.Graphs.Paths.Walks

/-!
# Shortest paths by repeated squaring (Lemma 12.10)

After `t` min-plus squarings, the matrix holds the least weights of walks with at most `2 ^ t` edges. All these weights
have absolute value at most some number `L`, and `2 L + 1` stands for infinity.
-/

noncomputable section
namespace MerklePuzzles

variable {n W L k : ℕ} {G : WeightedDigraph n W} {D : Fin n → Fin n → ℤ}

/-- `D` holds the least weights of walks with at most `k` edges. -/
structure Lightest (G : WeightedDigraph n W) (L k : ℕ) (D : Fin n → Fin n → ℤ) : Prop where
  attained : ∀ u v, D u v = (2 * L + 1 : ℕ) ∨ Within G u k v (D u v)
  le : ∀ {u v d}, Within G u k v d → D u v ≤ d

/-- The matrix of the graph, with zeros on the diagonal. -/
def edgeWeights (G : WeightedDigraph n W) (L : ℕ) (u v : Fin n) : ℤ :=
  if u = v then 0 else (G u v).elim ((2 * L + 1 : ℕ) : ℤ) fun w => w.val

/-- A sum above `L` has an infinite term. -/
def saturate (L : ℕ) (d : ℤ) : ℤ := if d ≤ L then d else (2 * L + 1 : ℕ)

theorem lightest_edgeWeights (cycles : ∀ u d, Walk G u u d → 0 ≤ d) : Lightest G L 1 (edgeWeights G L) where
  attained u v := by
    unfold edgeWeights
    split_ifs with eq
    · exact .inr (eq ▸ .nil)
    · rcases edge : G u v with _ | w
      exacts [.inl rfl, .inr (Within.one_iff.2 (.inr ⟨w, edge, rfl⟩))]
  le {u v d} h := by
    unfold edgeWeights
    split_ifs with eq
    · subst eq; exact cycles _ _ h.walk
    · obtain ⟨w, edge, rfl⟩ := (Within.one_iff.1 h).resolve_left (eq ·.1)
      rw [edge]; exact le_rfl

theorem Lightest.range (h : Lightest G L k D) (room : k * W ≤ L) (u v : Fin n) : -L ≤ D u v ∧ D u v ≤ 2 * L + 1 := by
  rcases h.attained u v with eq | walk
  · omega
  · have := abs_le.1 walk.bound; omega

/-- One squaring doubles the number of edges. -/
theorem Lightest.square (h : Lightest G L k D) (room : (k + k) * W ≤ L) :
    Lightest G L (k + k) fun u v => saturate L (minPlus D D u v) where
  attained u v := by
    unfold saturate
    split_ifs with finite
    · obtain ⟨z, eq⟩ := minPlus_attained D D u v
      have half : k * W ≤ L := (Nat.mul_le_mul_right W (by omega)).trans room
      have := h.range half u z
      have := h.range half z v
      exact .inr (eq ▸ ((h.attained u z).resolve_left (by omega)).append ((h.attained z v).resolve_left (by omega)))
    · exact .inl rfl
  le {u v d} walk := by
    obtain ⟨z, e, start, rest⟩ := walk.split
    have := h.le start
    have := h.le rest
    have := minPlus_le D D u v z
    have := abs_le.1 walk.bound
    unfold saturate
    split_ifs <;> omega

/-- The matrix after `t` squarings. -/
def squarings (G : WeightedDigraph n W) (L : ℕ) : ℕ → Square n (2 * L + 1)
  | 0 => fun u v => Bounded.of _ (edgeWeights G L u v)
  | t + 1 => fun u v => Bounded.of _ (saturate L (minPlus (squarings G L t · ·) (squarings G L t · ·) u v))

theorem lightest_squarings (cycles : ∀ u d, Walk G u u d → 0 ≤ d) (t : ℕ) (room : 2 ^ t * W ≤ L) :
    Lightest G L (2 ^ t) (squarings G L t · ·) := by
  have stored {k : ℕ} {D : Fin n → Fin n → ℤ} (h : Lightest G L k D) (room : k * W ≤ L) :
      Lightest G L k fun u v => (Bounded.of (2 * L + 1) (D u v)).val := by
    convert h using 1
    exact funext fun u => funext fun v => Bounded.val_of (by have := h.range room u v; omega)
  induction t with
  | zero => exact stored (lightest_edgeWeights cycles) room
  | succ t ih =>
    rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by omega] at room ⊢
    exact stored ((ih ((Nat.mul_le_mul_right W (Nat.le_add_right ..)).trans room)).square room) room

/-- Read a distance from the last matrix. -/
def readDistance (B : ℕ) (d : ℤ) : Option (Bounded B) := if h : |d| ≤ B then some ⟨d, h⟩ else none

/-- Without negative cycles, walks of `n` edges give the distances. -/
theorem Lightest.correct {c : ℕ} {G : WeightedDigraph n (n ^ c)} (h : Lightest G L k D)
    (cycles : (shortestPaths c n).valid G) (long : n ≤ k) (room : k * n ^ c ≤ L) :
    (shortestPaths c n).correct G fun u v => readDistance (n * n ^ c) (D u v) := by
  intro u v
  have := (Nat.mul_le_mul_right (n ^ c) long).trans room
  have below {d : ℤ} (walk : Walk G u v d) : D u v ≤ d ∧ D u v ≤ (n * n ^ c : ℕ) ∧ -(n * n ^ c : ℕ) ≤ d := by
    obtain ⟨e, le, short⟩ := walk.shorten cycles
    have := h.le (short.mono long)
    have := abs_le.1 short.bound
    omega
  by_cases finite : |D u v| ≤ (n * n ^ c : ℕ)
  · simp only [readDistance, dite_eq_left finite]
    exact ⟨((h.attained u v).resolve_left (by have := abs_le.1 finite; omega)).walk, fun d walk => (below walk).1⟩
  · simp only [readDistance, dite_eq_right finite]
    intro d walk
    have := below walk
    have := below ((h.attained u v).resolve_left (by omega)).walk
    exact finite (abs_le.2 (by omega))

variable [Scale] [Model] {good : Filter ℕ} {a : ℝ}

attribute [local instance] Grows.length

/-- **All the distances** take `log n` min-plus products. -/
theorem FindsTriangles.distances (h : FindsTriangles (fun N => N) good a) (le : 2 ≤ a) (c : ℕ) :
    ∃ f : ∀ N, WeightedDigraph N (N ^ c) → Fin N → Fin N → Option (Bounded (N * N ^ c)),
      Computes good a f ∧ ∀ N G, (shortestPaths c N).valid G → (shortestPaths c N).correct G (f N G) := by
  have : Param fun N => 2 ^ logScale N := .pow (Grows.scale.round_up fun _ => 2).poly
  obtain ⟨L, _, room⟩ : ∃ L : ℕ → ℕ, Param L ∧ ∀ N, 2 ^ logScale N * N ^ c ≤ L N :=
    ⟨fun N => 2 ^ logScale N * N ^ c, inferInstance, fun _ => le_rfl⟩
  have := Short.bounded fun N => 2 * L N + 1
  have twice : Fast a fun N (p : WeightedDigraph N (N ^ c) × ℕ × Square N (2 * L N + 1)) => (p.2.2, p.2.2) :=
    .of_local
  have round := ((h.minPlus le fun N => 2 * L N + 1).comp twice.computes).step
    fun N _ Z (u v : Fin N) => Bounded.of (2 * L N + 1) (saturate (L N) (Z u v))
  have start : Fast a fun N (G : WeightedDigraph N (N ^ c)) u v =>
    Bounded.of (2 * L N + 1) (edgeWeights G (L N) u v) := .of_local
  have all := Computes.loop logScale (fun N G => squarings G (L N)) start round fun _ _ _ _ => rfl
  exact ⟨_, all.step fun N _ D (u v : Fin N) => readDistance (N * N ^ c) (D u v), fun N G cycles =>
    (lightest_squarings cycles _ (room N)).correct cycles ((le_scale N).trans (scale_lt_two_pow N).le) (room N)⟩

end MerklePuzzles
