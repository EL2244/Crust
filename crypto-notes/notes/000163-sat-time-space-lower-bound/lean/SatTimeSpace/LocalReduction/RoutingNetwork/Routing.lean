import Mathlib
/-!
# Routing

Each of 2^m outputs wants a copy of one of 2^m inputs. The network has 2^(m+1) wires in each of O(m²)
layers, and a wire copies one of two fixed wires of the layer before.

The switches are set as in a radix sort on the numbers of the outputs. In round `k`, the copies for
the outputs whose bit `k` is 1 move to the upper half of the wires. Then all copies are packed into the
lower half, in order.
-/
namespace SatTimeSpace.Network

/-! ## Moving and packing -/

/-- The switches of `D` layers can be set so that the wire at `x` carries the input `g x`. At layer
`l`, that wire copies the one at `x` or the one at `a l x`. -/
def Reach (a : ℕ → ℕ → ℕ) (D : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ G : ℕ → ℕ → ℕ, (∀ x, G 0 x = x) ∧ (∀ l, D ≤ l → G l = g) ∧
    ∀ l x, G (l + 1) x = G l x ∨ G (l + 1) x = G l (a l x)

variable {a : ℕ → ℕ → ℕ} {D : ℕ} {g : ℕ → ℕ}

theorem Reach.step {h : ℕ → ℕ} (reach : Reach a D g) (copies : ∀ x, h x = g x ∨ h x = g (a D x)) :
    Reach a (D + 1) h := by
  obtain ⟨G, first, last, layers⟩ := reach
  refine ⟨fun l => if l ≤ D then G l else h, by simp [first], fun l _ => ite_eq_right (by omega),
    fun l x => ?_⟩
  dsimp only
  rcases Nat.lt_trichotomy l D with old | rfl | beyond
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact layers l x
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), last l (by omega)]; exact copies x
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact .inl rfl

/-- One layer moves each member `p` from `pos p` to `pos' p`, if there are wires for these moves
and no two different ones end at the same place. -/
theorem Reach.move (reach : Reach a D g) (P : ℕ → Prop) (pos pos' : ℕ → ℕ)
    (apart : ∀ p q, P p → P q → pos' p = pos' q → pos p = pos q)
    (wired : ∀ p, P p → pos p = pos' p ∨ pos p = a D (pos' p)) :
    ∃ h, Reach a (D + 1) h ∧ ∀ p, P p → h (pos' p) = g (pos p) := by
  classical
  refine ⟨fun x => if ∃ p, P p ∧ pos' p = x ∧ pos p = x then g x else g (a D x),
    reach.step fun x => by split <;> simp, fun p hp => ?_⟩
  dsimp only
  split
  next someoneStays =>
    obtain ⟨q, hq, same, stays⟩ := someoneStays
    rw [← stays, apart q p hq hp same]
  next nobodyStays => rw [(wired p hp).resolve_left fun stays => nobodyStays ⟨p, hp, rfl, stays⟩]

/-- The place of member `p` after `k` layers of packing. It has to move down by the number of gaps
below it, and the lowest `k` bits of that number are done. -/
def place (P : Finset ℕ) (k p : ℕ) : ℕ :=
  Nat.count (· ∈ P) p + 2 ^ k * ((p - Nat.count (· ∈ P) p) / 2 ^ k)

/-- The members never collide, since a later one has at least as many gaps below it. -/
theorem place_strictMonoOn (P : Finset ℕ) (k : ℕ) : StrictMonoOn (place P k) P := by
  have gaps : Monotone fun p => p - Nat.count (· ∈ P) p :=
    monotone_nat_of_le_succ fun p => by rw [Nat.count_succ]; split <;> omega
  exact fun p hp q _ before => add_lt_add_of_lt_of_le (Nat.count_strict_mono hp before)
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right (gaps before.le)))

theorem place_le (P : Finset ℕ) (k p : ℕ) : place P k p ≤ p := by
  grw [place, Nat.mul_div_le, Nat.add_sub_cancel' (Nat.count_le _)]

/-- In the end there are no gaps. -/
theorem place_lt_card {P : Finset ℕ} {k p : ℕ} (hp : p ∈ P) (done : p < 2 ^ k) :
    place P k p < P.card := by
  rw [place, Nat.div_eq_of_lt (by omega)]
  simpa using Nat.count_lt_card (p := (· ∈ P)) P.finite_toSet hp

theorem place_succ (P : Finset ℕ) (k p : ℕ) :
    place P k p = place P (k + 1) p ∨ place P k p = place P (k + 1) p + 2 ^ k := by
  rw [place, place, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_assoc, Nat.add_assoc,
    ← Nat.mul_succ]
  generalize (p - Nat.count (· ∈ P) p) / 2 ^ k = left
  exact (by omega : left = 2 * (left / 2) ∨ left = 2 * (left / 2) + 1).imp
    (congrArg (_ + 2 ^ k * ·)) (congrArg (_ + 2 ^ k * ·))

/-- Layers with the shifts 1, 2, 4, … pack any set of wires, keeping their order. -/
theorem Reach.pack {N : ℕ} (reach : Reach a D g) (P : Finset ℕ) (within : ∀ p ∈ P, p < N)
    (K : ℕ) (shifts : ∀ k x, k < K → x + 2 ^ k < N → a (D + k) x = x + 2 ^ k) :
    ∃ h, Reach a (D + K) h ∧ ∀ p ∈ P, h (place P K p) = g p := by
  induction K with
  | zero => exact ⟨g, reach, fun p _ => by simp [place, Nat.count_le]⟩
  | succ K ih =>
    obtain ⟨h, reach, carried⟩ := ih fun k x _ => shifts k x (by omega)
    obtain ⟨h', reach, moved⟩ := reach.move (· ∈ P) (place P K) (place P (K + 1))
      (fun p q hp hq same => by rw [(place_strictMonoOn P _).injOn hp hq same]) fun p hp =>
      (place_succ P K p).imp_right fun down => by
        have := (place_le P K p).trans_lt (within p hp)
        rwa [shifts K _ (by omega) (by omega)]
    exact ⟨h', reach, fun p hp => (moved p hp).trans (carried p hp)⟩

/-! ## Sorting -/

/-- The second wire that the wire at `x` may copy at layer `l`. A round consists of a layer that
copies to the upper half, and m + 1 layers that pack. -/
def partner (m l x : ℕ) : ℕ :=
  if l % (m + 1 + 1) = 0 then x - 2 ^ m else (x + 2 ^ (l % (m + 1 + 1) - 1)) % (2 * 2 ^ m)

/-- After `k` rounds, the input that output `i` wants is on the wire `pos i`, and these wires are
ordered by the lowest `k` bits of `i`. -/
theorem sorted_by_low_bits (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ m, f i < 2 ^ m) (k : ℕ) :
    ∃ g pos : ℕ → ℕ, Reach (partner m) (k * (m + 1 + 1)) g ∧ (∀ i < 2 ^ m, pos i < 2 ^ m) ∧
      (∀ i < 2 ^ m, g (pos i) = f i) ∧
      ∀ i j, i < 2 ^ m → j < 2 ^ m → i % 2 ^ k < j % 2 ^ k → pos i < pos j := by
  induction k with
  | zero =>
    exact ⟨fun x => x, f, ⟨fun _ x => x, fun _ => rfl, fun _ _ => rfl, fun _ _ => .inl rfl⟩, hf,
      fun _ _ => rfl, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨g, pos, reach, low, carried, sorted⟩ := ih
    -- The copies for the outputs whose bit `k` is 1 move to the upper half.
    obtain ⟨up, halves⟩ : ∃ up : ℕ → ℕ, ∀ i, (i / 2 ^ k % 2 = 0 ∧ up i = pos i) ∨
        (i / 2 ^ k % 2 = 1 ∧ up i = pos i + 2 ^ m) :=
      ⟨fun i => if i / 2 ^ k % 2 = 0 then pos i else pos i + 2 ^ m,
        fun i => by dsimp only; split <;> omega⟩
    have within (i) (hi : i < 2 ^ m) : up i < 2 * 2 ^ m := by
      have := halves i; have := low i hi; omega
    obtain ⟨g₁, reach, moved⟩ := reach.move (· < 2 ^ m) pos up
      (fun i j hi hj _ => by
        have := halves i; have := halves j; have := low i hi; have := low j hj; omega)
      fun i _ => by rw [partner, ite_eq_left (Nat.mul_mod_left _ _)]; have := halves i; omega
    -- Then the wires that are in use are packed.
    let inUse := (Finset.range (2 ^ m)).image up
    have used {i} (hi : i < 2 ^ m) : up i ∈ inUse := Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    obtain ⟨g₂, reach, packed⟩ := reach.pack (N := 2 * 2 ^ m) inUse (by simpa [inUse]) (m + 1)
      fun s x _ inside => by
        rw [partner, Nat.add_assoc _ 1 s, Nat.mul_add_mod_of_lt (by omega), ite_eq_right (by omega),
          Nat.add_sub_cancel_left, Nat.mod_eq_of_lt inside]
    rw [show k * (m + 1 + 1) + 1 + (m + 1) = (k + 1) * (m + 1 + 1) by ring] at reach
    refine ⟨g₂, fun i => place inUse (m + 1) (up i), reach, fun i hi => ?_,
      fun i hi => by rw [packed _ (used hi), moved i hi, carried i hi],
      fun i j hi hj before => place_strictMonoOn inUse _ (used hi) (used hj) ?_⟩
    · exact (place_lt_card (used hi) (by have := within i hi; omega)).trans_le
        (Finset.card_image_le.trans_eq (Finset.card_range _))
    · rw [Nat.mod_pow_succ, Nat.mod_pow_succ] at before
      have := low i hi
      have := sorted i j hi hj
      have := Nat.mod_lt j (Nat.two_pow_pos k)
      rcases halves i with ⟨bit, _⟩ | ⟨bit, _⟩ <;> rcases halves j with ⟨bit', _⟩ | ⟨bit', _⟩ <;>
        rw [bit, bit'] at before <;> omega

/-- **The network carries every map** from the outputs to the inputs. -/
theorem reach_all (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ m, f i < 2 ^ m) :
    ∃ g, Reach (partner m) (m * (m + 1 + 1)) g ∧ ∀ i < 2 ^ m, g i = f i := by
  obtain ⟨g, pos, reach, low, carried, sorted⟩ := sorted_by_low_bits m f hf m
  -- An increasing map from the numbers below 2^m to themselves is the identity.
  have increasing : StrictMono fun i : Fin (2 ^ m) => Fin.mk (pos i) (low i i.2) :=
    fun i j before => sorted i j i.2 j.2 (by rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2])
  have fixed (i) (hi : i < 2 ^ m) : pos i = i := congrArg Fin.val (increasing.apply_eq (x := ⟨i, hi⟩))
  exact ⟨g, reach, fun i hi => by rw [← carried i hi, fixed i hi]⟩

end SatTimeSpace.Network
