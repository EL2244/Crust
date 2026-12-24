import QuantumIdealCipher.Convert.Fill

/-! # Finding a window that does not pass through the cipher

The map between the worlds first completes the chains through the cipher. After that it needs to look only for
consecutive rounds, which it recognizes by tests on triples of entries. The first two entries of such a window are its
*seed*, and determine the cycle. The paper's counterpart is Procedure 12.5. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Closure Classical
variable {net : Network} {n : ℕ} {V V' ι κ : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']
  {F : Oracle net.roundShape V}

/-! ## The coordinates from which a cycle is completed -/

/-- The level of the vertex between the two entries of a seed. -/
abbrev levelOf (seed : Option (Fin net.r × κ × κ)) : Option ℕ := seed.map (·.1.val + 1)

/-- The coordinates that the two entries of a seed determine, or else those of a cipher entry. -/
def origin (slot : κ → Option (net.Round V)) (cipher : Option (net.Cipher V)) (seed : Option (Fin net.r × κ × κ)) :
    net.Coord → V :=
  (seed.elim (Trace.ofCipher ⟨default, wordOf cipher⟩) fun g =>
    Trace.ofPair (net := net) ⟨(g.1, default), wordOf (slot g.2.1)⟩ ⟨default, wordOf (slot g.2.2)⟩).coordsIn
      (given net (levelOf seed))

/-- They are sums of the words of those entries. -/
theorem map_origin (f : V →ₗ[F2] V') (slot : κ → Option (net.Round V)) (cipher : Option (net.Cipher V))
    (seed : Option (Fin net.r × κ × κ)) (c : net.Coord) : f (origin slot cipher seed c) =
      origin (fun k => (slot k).map (Entry.map f)) (cipher.map (Entry.map f)) seed c := by
  have coords (t : Trace net V) (done) : f (t.coordsIn done c) = (t.map f).coordsIn done c := by
    cases c <;> simp [Trace.coordsIn, apply_ite f]
  have entry {σ : Shape} (tag : σ.Tag) (e : Option (Entry σ V)) :
      Entry.map f ⟨tag, wordOf e⟩ = ⟨tag, wordOf (e.map (Entry.map f))⟩ :=
    Entry.ext rfl (funext (map_wordOf f e))
  cases seed <;> simp only [origin, coords, Option.elim, Trace.map_ofCipher, Trace.map_ofPair, entry]

omit [Module F2 V] in
theorem coordsIn_eq {Z : Cycle F} {t : Trace net V} {done : Set ℕ} (zero : net.d = 2 → t.mask = 0)
    (mask : net.d = 1 → t.mask = Z.mask) (x : ∀ c < net.r + net.d, c ∈ done → t.x c = Z.x c) :
    t.coordsIn done = Z.coordsIn done := by
  funext c
  cases c with
  | none => exact net.d_eq.elim mask fun d => (zero d).trans (Z.mask_eq d).symm
  | some c => exact ite_congr rfl (x c c.2) fun _ => rfl

omit [Module F2 V] in
theorem origin_cipher (slot : κ → Option (net.Round V)) (Z : Cycle F) :
    origin slot (some Z.cipher) none = Z.coordsIn (given net none) := by
  obtain ⟨first, last⟩ := Trace.cipher_eq_iff.1 (Trace.cipher_ofCipher Z.cipher)
  refine coordsIn_eq (t := .ofCipher Z.cipher) (fun _ => dite_eq_right (by omega)) first.mask ?_
  rintro c lt (plaintext | ciphertext)
  · exact first.x c c.zero_le (by omega)
  · exact last.x c ciphertext lt

theorem origin_pair {slot : κ → Option (net.Round V)} {Z : Cycle F} {i j : Fin net.r} {a b : κ}
    (cipher : Option (net.Cipher V)) (next : j.val = i + 1) (ha : slot a = some (Z.round i))
    (hb : slot b = some (Z.round j)) : origin slot cipher (some (i, a, b)) = Z.coordsIn (given net (some (i + 1))) := by
  have agree := next ▸ Z.agreeAt_ofPair next
  simp only [origin, Option.elim, ha, hb]
  exact coordsIn_eq (t := .ofPair (Z.round i) (Z.round j)) (fun d => ite_eq_left d) agree.mask
    fun c _ mem => agree.x c mem.1 mem.2

/-! ## Seeds -/

/-- `R` has a window of `Z` that begins at round `i` and does not pass through the cipher. -/
structure Straight (R : Set (net.Round V)) (Z : Cycle F) (i : ℕ) : Prop where
  fits : i + net.d + 2 ≤ net.r
  mem : ∀ j : Fin net.r, i ≤ j → j < i + net.d + 2 → Z.round j ∈ R

/-- A key, a round, and the slots of the entries of that round and the next. -/
abbrev Seed (net : Network) (ι : Type) : Type := net.Key × Fin net.r × ι × ι

section
variable (tag : ι ⊕ Fin n × Fin net.r → Option net.roundShape.Tag)
  (linked : (a b c : ι ⊕ Fin n × Fin net.r) → Prop) (same : (a b : ι ⊕ Fin n × Fin net.r) → Prop)

/-- According to the tags and the outcomes of the tests, the slots `τ i`, `τ (i + 1)`, … hold a new window. -/
structure NewWindow (key : net.Key) (i : ℕ) (τ : ℕ → ι ⊕ Fin n × Fin net.r) : Prop where
  fits : i + net.d + 2 ≤ net.r
  tags : ∀ j : Fin net.r, i ≤ j → j < i + net.d + 2 → tag (τ j) = some (j, key)
  links : ∀ j, i ≤ j → j < i + net.d → linked (τ j) (τ (j + 1)) (τ (j + 2))
  /-- It lies on no cycle of the log. -/
  new : ∀ k, ¬ ∀ j : Fin net.r, i ≤ j → j < i + net.d + 2 → same (.inr (k, j)) (τ j)

/-- The seed begins a new window. -/
def IsSeed : Seed net (ι ⊕ Fin n × Fin net.r) → Prop
  | (key, i, a, b) => ∃ τ, τ i.val = a ∧ τ (i + 1) = b ∧ NewWindow tag linked same key i τ

end

/-- The same, in terms of the entries themselves. -/
def SeedOf (slot : ι ⊕ Fin n × Fin net.r → Option (net.Round V)) : Seed net (ι ⊕ Fin n × Fin net.r) → Prop :=
  IsSeed (fun a => (slot a).map Entry.tag)
    (fun a b c => Sim.link (wordOf (slot a)) (wordOf (slot b)) (wordOf (slot c)) = 0) fun a b => slot a = slot b

/-- An entry that is linked to two consecutive rounds of a cycle is its next round. -/
theorem eq_round_of_link {Z : Cycle F} {k : ℕ} (lt : k + 2 < net.r) {w : net.Round V} (mem : w ∈ F.entries)
    (tag : w.tag = (⟨k + 2, lt⟩, Z.key))
    (link : Sim.link (Z.round ⟨k, by omega⟩).word (Z.round ⟨k + 1, by omega⟩).word w.word = 0) :
    w = Z.round ⟨k + 2, lt⟩ := by
  have input := (Sim.link_eq_zero_iff Z.toTrace (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩) rfl w).1 link
  refine Oracle.eq_of_same_point (b := false) mem (Z.round_mem _) (Point.ext rfl tag (funext ?_))
  rintro (l | l)
  · exact l.elim0
  · exact Subsingleton.elim 0 l ▸ input.symm

variable {old : ι → Option (net.Round V)} {log : Fin n → Option (Cycle F)}

/-- A seed belongs to a cycle that has a window and is not yet in the log. -/
theorem SeedOf.exists_cycle (sound : contents old ⊆ F.entries) {key i a b}
    (h : SeedOf (rounds old log) (key, i, a, b)) (cipher : Option (net.Cipher V)) :
    ∃ Z : Cycle F, Z.key = key ∧ Z ∉ contents log ∧ Straight (contents (rounds old log)) Z i ∧
      origin (rounds old log) cipher (some (i, a, b)) = Z.coordsIn (given net (some (i + 1))) := by
  have bounds := net.bounds
  obtain ⟨τ, rfl, rfl, fits, tags, links, new⟩ := h
  have entry (j) (low : i.val ≤ j) (high : j < i + net.d + 2) :
      ∃ w ∈ F.entries, rounds old log (τ j) = some w ∧ w.tag = (⟨j, by omega⟩, key) :=
    (Option.map_eq_some_iff.1 (tags ⟨j, by omega⟩ low high)).imp fun w h => ⟨rounds_mem log sound _ w h.1, h⟩
  -- The first two entries determine a cycle, and the links put the others on it.
  obtain ⟨w, hw, first, tag⟩ := entry i le_rfl (by omega)
  obtain ⟨w', hw', second, tag'⟩ := entry (i + 1) (by omega) (by omega)
  obtain ⟨Z, left, right⟩ := Cycle.exists_of_pair (j := ⟨i + 1, by omega⟩) hw hw' (by rw [tag]) (by rw [tag, tag'])
  rw [tag] at left
  subst left right
  obtain rfl : Z.key = key := congrArg Prod.snd tag
  have onCycle (j) : ∀ lt : j < net.r, i.val ≤ j → j < i + net.d + 2 →
      rounds old log (τ j) = some (Z.round ⟨j, lt⟩) := by
    induction j using Nat.strong_induction_on with | _ j ih => ?_
    intro lt low high
    obtain rfl | rfl | far : j = i ∨ j = i + 1 ∨ i + 2 ≤ j := by omega
    · exact first
    · exact second
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    obtain ⟨w, hw, third, tag⟩ := entry _ low high
    have link := links k (by omega) (by omega)
    rw [ih k (by omega) (by omega) (by omega) (by omega), ih (k + 1) (by omega) (by omega) (by omega) (by omega),
      third] at link
    rw [third, eq_round_of_link lt hw tag link]
  refine ⟨Z, rfl, fun ⟨k, logged⟩ => new k fun j low high => ?_, ⟨fits, fun j low high => ?_⟩, ?_⟩
  · exact Eq.trans (by simp [rounds, logged]) (onCycle j j.2 low high).symm
  · exact ⟨_, onCycle j j.2 low high⟩
  · exact origin_pair cipher rfl first second

/-- Conversely, such a cycle gives a seed. -/
theorem Straight.exists_seed {Z : Cycle F} {i : ℕ} (h : Straight (contents (rounds old log)) Z i)
    (new : Z ∉ contents log) : ∃ seed, SeedOf (rounds old log) seed := by
  have bounds := net.bounds
  have fits := h.fits
  have found (j) :
      ∃ a, ∀ lt : j < net.r, i ≤ j → j < i + net.d + 2 → rounds old log a = some (Z.round ⟨j, lt⟩) := by
    by_cases inside : i ≤ j ∧ j < i + net.d + 2
    · exact (h.mem ⟨j, by omega⟩ inside.1 inside.2).imp fun _ slot _ _ _ => slot
    · exact (h.mem ⟨i, by omega⟩ le_rfl (show i < _ by omega)).imp fun _ _ _ low high => (inside ⟨low, high⟩).elim
  choose τ slots using found
  refine ⟨(Z.key, ⟨i, by omega⟩, _, _), τ, rfl, rfl, fits, fun j low high => congrArg _ (slots j j.2 low high),
    fun j (_ : i ≤ j) (_ : j < i + _) => ?_, fun k same => ?_⟩
  · rw [slots j (by omega) (by omega) (by omega), slots (j + 1) (by omega) (by omega) (by omega),
      slots (j + 2) (by omega) (by omega) (by omega)]
    exact (Sim.link_eq_zero_iff Z.toTrace (i := ⟨j, by omega⟩) (j := ⟨j + 1, by omega⟩) rfl _).2 rfl
  · -- A logged cycle with the same first two rounds would be `Z`.
    have logged (j lt low high) := (same ⟨j, lt⟩ low high).trans (slots j lt low high)
    obtain ⟨Y, inLog, first⟩ := Option.map_eq_some_iff.1 (logged i (by omega) le_rfl (show i < i + _ + _ by omega))
    have second := logged (i + 1) (by omega) (Nat.le_succ _) (show i + 1 < i + _ + _ by omega)
    simp only [rounds, Sum.elim_inr, inLog, Option.map_some, Option.some.injEq] at second
    exact new ⟨k, Cycle.eq_of_rounds (.inl rfl) first second ▸ inLog⟩

end QuantumIdealCipher.Convert
