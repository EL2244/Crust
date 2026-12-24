import SmallMemory.Attacks.Grover.DistinctNames
import SmallMemory.Attacks.Grover.Search

/-!
# Lookups, level by level

A lookup of `k ≈ N / B` names searches the table in `4 k` blocks of `B` rows. Each of its steps opens `4 k` rows, and fetching
their tokens is the same task one level down.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
variable {n h t v m q k B : ℕ} {τ : Transcript n h} {δ : NNReal}

/-- With `q` queries and `m` qubits, Eve looks up any `k` names at the vertex `(t, v)`. -/
def LooksUp (τ : Transcript n h) (δ : NNReal) (k t v m q : ℕ) : Prop :=
  ∀ names : Fin k → ZMod (size n h (t + 1)), Computes (Run.hash (τ := τ)) δ m q fun r x => r.lookup t v (names x)

/-- With `q` queries and `m` qubits, Eve opens any `k` rows of the vertex `(t, v)`. -/
def Opens (τ : Transcript n h) (δ : NNReal) (k t v m q : ℕ) : Prop :=
  ∀ rows : Fin k → ZMod (size n h t), Computes (Run.hash (τ := τ)) δ m q fun r x => r.content t v (rows x)

theorem opens_leaf (hv : v < width n h 0) : Opens τ δ k 0 v (2 * (k * cell n)) (1 + 2 * k) := fun rows => by
  obtain ⟨ask, read, opened⟩ := content_leaf τ hv
  have answers := Computes.tuple fits_output fun x => Computes.ask (H := Run.hash (τ := τ)) (δ := δ) (m := 0) (ask (rows x))
  exact Samples.mono (answers.map ((fits_content h.zero_le).tuple k) (fun y x => read (rows x) (y x))
    fun r => funext fun x => opened r (rows x)) (by omega) (by omega)

theorem opens_parent (ht : t < h) (hv : v < width n h (t + 1)) (children : ∀ ℓ : Fin 4, LooksUp τ δ k t (4 * v + ℓ) m q) :
    Opens τ δ k (t + 1) v (6 * (k * cell n) + m) (1 + 2 * (4 * q + k)) := fun rows => by
  obtain ⟨needs, ask, read, opened⟩ := content_parent τ ht hv
  have tokens := Computes.tuple (m := k * cell n + m) (fits_token.tuple k) fun ℓ =>
    Samples.mono (children ℓ fun x => needs ℓ (rows x)) (Nat.le_add_left _ _) le_rfl
  have answers := tokens.bind ((fits_token.tuple k).tuple 4) fun tokens =>
    Computes.tuple fits_output fun x => Computes.ask (ask (rows x) (tokens · x))
  exact Samples.mono (answers.map ((fits_content ht).tuple k) (fun s x => read (rows x) (s.1 · x) (s.2 x))
    fun r => funext fun x => opened r (rows x)) (by omega) (by omega)

/-- The number of names in a lookup. -/
def capacity (n B : ℕ) : ℕ := 2 ^ n / B + 1

/-- The error, in norm, that a lookup adds to those of the lookups that it calls. -/
def lookupError (n B : ℕ) : NNReal := 2 * (capacity n B * (3 / 4) ^ n ^ 2)

/-- A lookup searches the table `n²` times, with about `√B` steps each. -/
theorem Opens.looksUp (opens : Opens τ (lookupError n B) (capacity n B) t v m q) (ht : t ≤ h) (hB : 0 < B) (hBN : B ≤ 2 ^ n) :
    LooksUp τ (lookupError n B) (capacity n B) t v ((12 * n ^ 2 + 16) * (capacity n B * cell n) + m)
      (1 + n ^ 2 * (16 * B.sqrt + 8) * q) := fun wanted => by
  classical
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let Blocks := Fin 4 × Fin (capacity n B)
  have blocks {α : Type} (fits : Fits α (cell n)) : Fits (Blocks → α) (4 * (capacity n B * cell n)) := by
    simpa [Blocks, mul_assoc] using fits.pi Blocks
  have opensBlocks (rows : Blocks → ZMod (size n h t)) :
      Computes (Run.hash (τ := τ)) (lookupError n B) (4 * (capacity n B * cell n) + m) (4 * q) fun r j => r.content t v (rows j) :=
    Samples.rename (Computes.tuple ((fits_content ht).tuple _) fun g : Fin 4 => opens fun x => rows (g, x))
      (Equiv.curry _ _ _).symm
  have room : 2 * 2 ^ (n + 1) ≤ Fintype.card (Blocks × Fin B) := by
    simp only [Blocks, Fintype.card_prod, Fintype.card_fin, pow_succ]
    linarith [show 2 ^ n < B * capacity n B from Nat.lt_mul_div_succ _ hB]
  have short : 2 * (n + 1 + 1) ≤ 4 * (capacity n B * cell n) := by
    linarith [Nat.le_mul_of_pos_left (n := capacity n B) (cell n) (Nat.succ_pos _), show n + 2 ≤ cell n by unfold cell; omega]
  obtain ⟨pl⟩ := nonempty_placement ((ZMod.card (size n h t)).trans_le (size_le (by omega))) room short
  have sparse : (2 ^ n / B : ℕ) * (Fintype.card (Fin B) / 2 ^ (n + 1) : ℝ) ≤ 1 / 2 := by
    have : ((2 ^ n / B : ℕ) : ℝ) * B ≤ 2 ^ n := by exact_mod_cast Nat.div_mul_le_self (2 ^ n) B
    rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ]
    linarith
  have place : Fits (Fin B) (cell n) := (Fits.of_card_le (a := n) (by simpa)).mono (by unfold cell; omega)
  have searches := pl.computes_wanted (wanted := named wanted) (times := n ^ 2) opensBlocks (card_named_le · v wanted)
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) sparse (by simp [lookupError, capacity])
    (blocks place) (blocks (fits_content ht)) ((fits_token.tuple (capacity n B)).mono (by omega))
    fun seen x => tokenAmong seen (wanted x)
  refine (searches.congr fun r => ?_).mono (le_of_eq (by ring)) (le_of_eq (by rw [Fintype.card_fin]; ring))
  exact congrArg _ (funext fun x => tokenAmong_congr fun y => (and_iff_right ⟨x, y, rfl⟩).symm)

/-- The factor that Eve loses at each level. -/
def factor (n B : ℕ) : ℕ := 275 * n ^ 2 * B.sqrt

theorem factor_pos (hn : 0 < n) (hB : 0 < B) : 0 < factor n B := by
  have := Nat.sqrt_pos.2 hB
  unfold factor
  positivity

/-- Each level multiplies the queries by `O(n² √B)`, and adds `O(n² k)` cells to the memory. -/
theorem looksUp (τ : Transcript n h) (hn : 0 < n) (hB : 0 < B) (hBN : B ≤ 2 ^ n) (ht : t ≤ h) (hv : v < width n h t) :
    LooksUp τ (lookupError n B) (capacity n B) t v ((t + 1) * ((12 * n ^ 2 + 22) * (capacity n B * cell n)))
      (capacity n B * factor n B ^ (t + 1)) := by
  have some : 0 < capacity n B := Nat.succ_pos _
  have more (t : ℕ) : capacity n B ≤ capacity n B * factor n B ^ t := Nat.le_mul_of_pos_right _ (Nat.pow_pos (factor_pos hn hB))
  have search {t v : ℕ} (ht : t ≤ h) (opens : Opens τ (lookupError n B) (capacity n B) t v
      (6 * (capacity n B * cell n) + t * ((12 * n ^ 2 + 22) * (capacity n B * cell n))) (11 * (capacity n B * factor n B ^ t))) :
      LooksUp τ (lookupError n B) (capacity n B) t v ((t + 1) * ((12 * n ^ 2 + 22) * (capacity n B * cell n)))
        (capacity n B * factor n B ^ (t + 1)) := fun wanted => by
    refine Samples.mono (opens.looksUp ht hB hBN wanted) (le_of_eq (by ring)) ?_
    have pos : 0 < n ^ 2 * (capacity n B * factor n B ^ t) := Nat.mul_pos (Nat.pow_pos hn) (some.trans_le (more t))
    rw [show factor n B ^ (t + 1) = factor n B ^ t * (275 * n ^ 2 * B.sqrt) from rfl]
    linarith [Nat.le_mul_of_pos_left (n ^ 2 * (capacity n B * factor n B ^ t)) (Nat.sqrt_pos.2 hB)]
  induction t generalizing v with
  | zero => exact search ht fun rows => Samples.mono (opens_leaf hv rows) (by omega) (by have := more 0; omega)
  | succ t ih =>
    exact search ht fun rows => Samples.mono (opens_parent ht hv (fun ℓ => ih (by omega) (child_lt_width ht hv ℓ)) rows) le_rfl
      (by have := more (t + 1); omega)

/-- One lookup at each of the top vertices, and one more query. -/
theorem computes_key (τ : Transcript n h) (hn : 40 ≤ n) (hh : h < n) (hB : 0 < B) (hBN : B ≤ 2 ^ n) :
    Computes (Run.hash (τ := τ)) (lookupError n B) (28 * n ^ 5 * capacity n B)
      (3 * n * (capacity n B * factor n B ^ (h + 1))) Run.key := by
  obtain ⟨ask, key⟩ := key_eq_hash τ
  have some : 0 < capacity n B := Nat.succ_pos _
  have tokens := Computes.tuple (fits_token.tuple _) fun v : Fin n =>
    looksUp τ (by omega) hB hBN le_rfl (v := v) (by simp) fun _ => τ.names v
  have answer := tokens.bind ((fits_token.tuple _).tuple n) fun tokens => Computes.ask (ask (tokens · ⟨0, some⟩))
  refine Samples.mono (answer.map (fits_output.mono (Nat.le_mul_of_pos_left _ some)) Prod.snd key) ?_ ?_
  · have : 1 + n + (h + 1) * (12 * n ^ 2 + 22) ≤ 14 * n ^ 3 := by
      linarith [Nat.mul_le_mul_right (12 * n ^ 2 + 22) (Nat.add_one_le_iff.2 hh), Nat.mul_le_mul_right n (Nat.mul_le_mul hn hn)]
    linarith [Nat.mul_le_mul this (Nat.mul_le_mul_left (capacity n B) (cell_le (n := n) (by omega)))]
  · linarith [Nat.le_mul_of_pos_right n (Nat.mul_pos some (Nat.pow_pos (n := h + 1) (factor_pos (n := n) (by omega) hB)))]

end SmallMemory.Attacks.Grover
