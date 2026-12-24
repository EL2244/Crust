import QuantumIdealCipher.Chains.Presentations

/-! # The chain of a cycle in a database

Starting from a known vertex, follow the entries of the database in both directions for as long as there are any. This
gives the chain of Definition 10.2, as an arc of the cycle through that vertex. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {Z : Cycle F}

/-- The arc consists of entries of the database and cannot be prolonged. It includes the cipher entry if that is
present. -/
structure IsChain (A : Database net V) (Z : Cycle F) (α : Arc net) : Prop where
  mask : Z.mask ∈ A.space
  x : ∀ c, α.Has c → Z.x c ∈ A.space
  round : ∀ j : Fin net.r, α.HasRound j → Z.round j ∈ A.rounds
  stops : ∀ j : Fin net.r, j = α.last.val ∨ j + 1 = α.first.val → Z.round j ∉ A.rounds
  wraps : α.Wraps → Z.cipher ∈ A.ciphers
  short : α.Wraps → α.last.val + net.r ≤ α.first.val + (net.d + 3)
  /-- The chain of a complete cycle runs from level 0 to level `r`. -/
  cipher : Z.cipher ∈ A.ciphers → α.Wraps ∨ α.first.val = 0 ∧ α.last.val = net.r

/-- The longest run of rounds with the property `P` that begins at level `i`. -/
theorem exists_run_right {r : ℕ} (P : Fin r → Prop) {i : ℕ} (hi : i ≤ r) :
    ∃ e : Fin (r + 1), i ≤ e ∧ (∀ j : Fin r, i ≤ j → j < e.val → P j) ∧ ∀ j : Fin r, j = e.val → ¬ P j := by
  classical
  have atEnd : i ≤ r ∧ ∀ j : Fin r, j = r → ¬ P j := ⟨hi, fun j _ => by omega⟩
  have stop : ∃ e, i ≤ e ∧ ∀ j : Fin r, j = e → ¬ P j := ⟨r, atEnd⟩
  obtain ⟨le, stops⟩ := Nat.find_spec stop
  refine ⟨⟨Nat.find stop, Nat.lt_succ_of_le (Nat.find_min' stop atEnd)⟩, le, fun j le lt => ?_, stops⟩
  by_contra no
  exact Nat.find_min stop lt ⟨le, fun j' same => Fin.ext same ▸ no⟩

/-- The longest run of rounds with the property `P` that ends at level `i`. -/
theorem exists_run_left {r : ℕ} (P : Fin r → Prop) {i : ℕ} (hi : i ≤ r) :
    ∃ s : Fin (r + 1), s ≤ i ∧ (∀ j : Fin r, s.val ≤ j → j < i → P j) ∧ ∀ j : Fin r, j + 1 = s.val → ¬ P j := by
  classical
  have run : ∃ s, ∀ j : Fin r, s ≤ j.val → j < i → P j := ⟨i, fun j _ _ => by omega⟩
  have le : Nat.find run ≤ i := Nat.find_min' run fun j _ _ => by omega
  refine ⟨⟨Nat.find run, by omega⟩, le, Nat.find_spec run, fun j (next : _ = Nat.find run) yes => ?_⟩
  refine Nat.find_min run (m := j) (by omega) fun j' le lt => ?_
  exact le.eq_or_lt.elim (fun same => Fin.ext same ▸ yes) fun _ => Nat.find_spec run j' (by omega) lt

namespace Database

/-- The vertices along a run of entries are all known if one of them is. -/
theorem Presents.x_mem_of_run (h : A.Presents F) {s i e : ℕ} (vertex : Z.VertexIn A.space i) (hs : s ≤ i) (hi : i ≤ e)
    (he : e ≤ net.r) (run : ∀ j : Fin net.r, s ≤ j → j < e → Z.round j ∈ A.rounds) {c : ℕ} (low : s ≤ c)
    (high : c < e + net.d) : Z.x c ∈ A.space := by
  have := net.bounds
  have along {l} : s ≤ l → l ≤ e → (Z.VertexIn A.space l ↔ Z.VertexIn A.space s) :=
    along_rounds he fun j a b => Cycle.vertexIn_succ_iff (h.rounds_in _ (run j a b))
  have first : Z.VertexIn A.space s := (along hs hi).1 vertex
  exact ((along (by omega) (min_le_right c e)).2 first).x c (by omega) (by omega)

/-- If the cipher entry is present and the cycle is incomplete, the chain consists of the runs at the two ends. -/
theorem Admissible.exists_chain_through_cipher (h : A.Admissible F) (cipher : Z.cipher ∈ A.ciphers)
    (incomplete : Z ∉ cycles F A.rounds) : ∃ α, IsChain A Z α := by
  have := net.bounds
  obtain ⟨start, finish⟩ := Cycle.cipher_in_iff.1 (h.ciphers_in _ cipher)
  obtain ⟨e, -, right, stopRight⟩ := exists_run_right (Z.round · ∈ A.rounds) net.r.zero_le
  obtain ⟨s, -, left, stopLeft⟩ := exists_run_left (Z.round · ∈ A.rounds) le_rfl
  -- Both runs lie on one short arc, since the database is admissible.
  have short : e.val + net.r ≤ s.val + (net.d + 3) := by
    obtain ⟨β, short, within⟩ := (h.short Z cipher).resolve_left incomplete
    have onArc (j) (lt : j < net.r) (side : j < e.val ∨ s.val ≤ j) : β.HasRound j :=
      within ⟨j, lt⟩ (side.elim (right ⟨j, lt⟩ j.zero_le) fun le => left ⟨j, lt⟩ le lt)
    have := onArc β.last; have := onArc (β.first - 1); have := onArc 0; have := onArc (net.r - 1)
    omega
  refine ⟨⟨s, e⟩, {
    mask := start.mask
    x c has := ?_
    round j has := ?_
    stops j side := side.elim (stopRight j) (stopLeft j)
    wraps _ := cipher
    short _ := short
    cipher _ := .inl (show e.val < s.val by omega) }⟩
  · obtain lt | ⟨le, lt⟩ | beyond : c < e + net.d ∨ s ≤ c ∧ c < net.r + net.d ∨ net.r + net.d ≤ c := by
      dsimp only [Arc.Has, Arc.Wraps] at has; omega
    · exact h.x_mem_of_run start le_rfl (by omega) (by omega) right (by omega) lt
    · exact h.x_mem_of_run finish (by omega) le_rfl le_rfl left le lt
    · exact Z.x_eq c beyond ▸ A.space.zero_mem
  · obtain lt | le : j < e.val ∨ s.val ≤ j := by dsimp only [Arc.HasRound, Arc.Wraps] at has; omega
    exacts [right j (by omega) lt, left j le j.2]

/-- Otherwise it is the run through a known vertex. -/
theorem Presents.exists_straight_chain (h : A.Presents F) (hZ : Z.Touches A.space)
    (whole : Z.cipher ∈ A.ciphers → Z ∈ cycles F A.rounds) : ∃ α, IsChain A Z α := by
  obtain ⟨i, hi, vertex⟩ := hZ
  obtain ⟨e, he, right, stopRight⟩ := exists_run_right (Z.round · ∈ A.rounds) hi
  obtain ⟨s, hs, left, stopLeft⟩ := exists_run_left (Z.round · ∈ A.rounds) hi
  have run (j : Fin net.r) (low : s.val ≤ j) (high : j < e.val) : Z.round j ∈ A.rounds :=
    (Nat.lt_or_ge j i).elim (left j low) fun le => right j le high
  have straight : ¬ e.val < s.val := by omega
  refine ⟨⟨s, e⟩, {
    mask := vertex.mask
    x c has := ?_
    round j has := ?_
    stops j side := side.elim (stopRight j) (stopLeft j)
    wraps wraps := (straight wraps).elim
    short wraps := (straight wraps).elim
    cipher cipher := .inr ⟨?_, ?_⟩ }⟩
  · obtain ⟨low, high⟩ := has.resolve_right fun h => straight h.1
    exact h.x_mem_of_run vertex hs he (by omega) run low high
  · obtain ⟨low, high⟩ := has.resolve_right fun h => straight h.1
    exact run j low high
  · exact by_contra fun (_ : s.val ≠ 0) => stopLeft ⟨s - 1, by omega⟩ (by dsimp only; omega) (whole cipher _)
  · exact by_contra fun (_ : e.val ≠ net.r) => stopRight ⟨e, by omega⟩ rfl (whole cipher _)

theorem Admissible.exists_chain (h : A.Admissible F) (hZ : Z.Touches A.space) : ∃ α, IsChain A Z α := by
  by_cases through : Z.cipher ∈ A.ciphers ∧ Z ∉ cycles F A.rounds
  · exact h.exists_chain_through_cipher through.1 through.2
  · exact h.exists_straight_chain hZ fun cipher => by_contra fun incomplete => through ⟨cipher, incomplete⟩

/-- The chain of a cycle that has a known vertex. It will turn out to be the only one. -/
def chain (A : Database net V) (Z : Cycle F) : Arc net := Classical.epsilon (IsChain A Z)

theorem Admissible.isChain (h : A.Admissible F) (hZ : Z.Touches A.space) : IsChain A Z (A.chain Z) :=
  Classical.epsilon_spec (h.exists_chain hZ)

end Database

/-- Round `j` is next to the arc, and its answer determines the coordinate `c`. -/
abbrev Arc.Boundary (α : Arc net) (j c : ℕ) : Prop := (j = α.last.val ∧ c = j + net.d) ∨ (j + 1 = α.first.val ∧ c = j)

/-- A coordinate off an arc is interior, or is determined by a round next to the arc. -/
theorem Arc.interior_or_boundary {α : Arc net} {c : ℕ} (lt : c < net.r + net.d) (off : ¬ α.Has c) :
    α.Interior c ∨ ∃ j : Fin net.r, α.Boundary j c := by
  by_cases right : c = α.last + net.d
  · exact .inr ⟨⟨α.last, by omega⟩, .inl ⟨rfl, right⟩⟩
  by_cases left : c + 1 = α.first
  · exact .inr ⟨⟨c, by omega⟩, .inr ⟨left, rfl⟩⟩
  · exact .inl ⟨lt, off, right, left⟩

end QuantumIdealCipher
