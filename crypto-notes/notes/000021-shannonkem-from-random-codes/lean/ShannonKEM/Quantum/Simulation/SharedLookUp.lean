import ShannonKEM.Quantum.Simulation.Network.Listing
import ShannonKEM.Quantum.Simulation.Network.SumsBelow
/-!
# Many look-ups in one table

A circuit that reads a table at an address in superposition is about as large as the table. But millions
of runs can share one such circuit, and then each pays only for its way through a sorting network. This
is the paper's "network for many look-ups".

We list the entries in the order of their keys, and load the difference between each and the one before.
The differences up to a query add up to the last entry whose key is not larger (`Network/SumsBelow`). An
entry carries its own key along, so that the query can tell whether it has found what it asked for.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Sum Function Finset
variable {W J Key Y : Type} [Fintype J] [Fintype Key] [Fintype Y] {κ y ω μ chunks : ℕ}

/-- The gates for `2^ω` look-ups of `y` bits, with keys of `κ` bits. The first term sorts the keys. The
second merges them with each chunk of the table, into a list of length `2^μ`. -/
def sharedGates (κ y ω μ chunks : ℕ) : ℕ :=
  2 ^ ω * (ω * (ω + 1) / 2) * (y + 5 * κ + 11) +
    chunks * 2 ^ μ * (μ * (2 * y + 6 * κ + 18) + 12 * y + 16 * κ + 20)

namespace Network

/-- Each query receives some entry with its key, and the right one if its own key is in `D`. -/
theorem fetch {a b L n : ℕ} (queries : Fintype.card J = 2 ^ (a + 1)) (keys : Fintype.card Key = κ)
    (length : Fintype.card Y = y) (total : 2 ^ (a + 1) + L = 2 ^ (b + 1))
    (few : chunks ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * chunks) (sizes : a < 27 ∧ b < 30 ∧ n ≤ 31 ∧ κ ≤ 47 ∧ y ≤ 1500)
    (D : Finset (Bits Key)) (room : D.card < chunks * L) (constant : Bit → W) (entry : Bits Key → Y → W) :
    ∃ f : RandomFunction → Bits W → Bits (J × Key) → Bits (J × (Key ⊕ Y)),
      Writes (sharedGates κ y (a + 1) (b + 1) chunks - 2 ^ (a + 1) * (4 * y + 4 * κ + 14)) 7600 f ∧
      ∀ R c, (∀ b, c (constant b) = b) → ∀ x j, ∃ found : Bits Key,
        ((fun i => x (j, i)) ∈ D → found = fun i => x (j, i)) ∧
          ∀ o, f R c x (j, o) = (found ⧺ c ∘ entry found) o := by
  obtain ⟨name⟩ : Nonempty (Fin (2 ^ (a + 1)) ≃ J) := ⟨Fintype.equivOfCardEq (by simp [queries])⟩
  obtain ⟨place, number, numbers⟩ := exists_numbering keys
  obtain ⟨key, sorted, member, sums⟩ :=
    exists_listing (D.image (number · - 1)) (card_image_le.trans_lt room)
  have even (n) : key n < 2 ^ (κ + 1) ∧ key n % 2 = 0 := by
    rcases member n with h | h
    · simp [h]
    · obtain ⟨x, -, h⟩ := mem_image.1 h
      have := numbers x
      omega
  -- The wires that hold an entry, and those that hold the entry before it.
  let index (e : Fin chunks × Fin L) : ℕ := finProdFinEquiv e
  let bits (m : ℕ) : Bits Key := fun i => digit (m + 1) (place (inr i))
  let stored (m : ℕ) : Key ⊕ Y → W := constant ∘ bits m ⧺ entry (bits m)
  let own e := stored (key (index e))
  let before e o := if index e = 0 then constant 0 else stored (key (index e - 1)) o
  let Ω := {c : Bits W // ∀ b, c (constant b) = b} × Bits (J × Key)
  let wires := (fun _ : J => constant 1) ⧺ constant ∘ digits (κ + 1) (key ∘ index) ⧺
    uncurry before ⧺ uncurry own
  let q (ω : Ω) j := number fun i => ω.2 (name j, i)
  have differences : Turns _ _ (fun ω : Ω => ω.2 ⧺ fun i => ω.1.1 (wires i)) fun ω =>
      (digits (κ + 1) (key ∘ index) ⧺ uncurry fun e o => ω.1.1 (before e o) + ω.1.1 (own e o)) ⧺
        digits (κ + 1) (q ω) :=
    ((Turns.add (fun ω : Ω => ω.1.1 ∘ uncurry before) fun ω => ω.1.1 ∘ uncurry own).beside fun ω =>
      digits (κ + 1) (key ∘ index) ⧺ fun p : J × (Unit ⊕ Key) =>
        ((fun _ => 1) ⧺ fun i => ω.2 (p.1, i)) p.2).rewire
      ((inr ∘ inr ∘ inl ⧺ fun p => ((fun _ => inr (inl p.1)) ⧺ fun i => inl (p.1, i)) p.2) ⧺
        inr ∘ inr ∘ inr)
      (Sum.map inl inr ⧺ fun p => inl (inr (name p.1, place.symm p.2)))
      (by rintro ω ((_ | ⟨_, _ | _⟩) | _ | _); exacts [ω.1.2 _, ω.1.2 1, rfl, rfl, rfl])
      (by
        rintro ω ((_ | _) | ⟨j, i⟩)
        exacts [rfl, rfl, by simpa [digits, q] using ((numbers _).2.2 (place.symm i)).symm])
  obtain ⟨S, stages⟩ : ∃ S, (a + 1) * (a + 1 + 1) / 2 = S := ⟨_, rfl⟩
  obtain ⟨f, gadget, spec⟩ := (differences.trans
    (Turns.sumsBelow total (Nat.pos_of_lt_mul_right room) few.1 q
    (key ∘ index) (fun ω e o => ω.1.1 (before e o) + ω.1.1 (own e o))
    (fun _ _ _ h => sorted (Nat.add_le_add_right h _)) (fun _ _ => (numbers _).1) (fun _ => (even _).1)
    (fun _ e _ h => Nat.zero_ne_one (((even (index e)).2.symm.trans (congrArg (· % 2) h)).trans
      (numbers _).2.1))
    stages)).gadget (Gadget.pair (Gadget.copy id injective_id) (Gadget.load wires))
  refine ⟨fun R c x p => f R c x (name.symm p.1, p.2), Gadget.keep gadget _
    (name.symm.injective.prodMap injective_id) ?_ ?_ (fun _ _ _ _ => rfl) fun _ _ _ => rfl,
    fun R c hc x j => ?_⟩
  · have whole : (2 : ℝ) ^ (b + 1) = 2 ^ (a + 1) + L := by exact_mod_cast total.symm
    have tree : (2 : ℝ) ^ n ≤ 2 * chunks := by exact_mod_cast few.2
    obtain ⟨more, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_lt_mul_right room)
    simp only [sharedGates, stages, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, queries, keys, length]
    push_cast at tree ⊢
    rw [whole]
    linarith [mul_le_mul_of_nonneg_left tree (show (0 : ℝ) ≤ 2 ^ (a + 1) * (κ + y) by positivity),
      show (0 : ℝ) ≤ 2 ^ (a + 1) * (more * (2 * κ + 18) + 2) +
        (more + 1) * L * (2 * y + 4 * κ + 18) by positivity]
  · have : (a + 1) * (a + 1 + 1) ≤ 27 * 28 := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨_, _, _, _, _⟩ : (S : ℝ) ≤ 378 ∧ (b : ℝ) ≤ 29 ∧ (n : ℝ) ≤ 31 ∧
        (κ : ℝ) ≤ 47 ∧ (y : ℝ) ≤ 1500 := by
      norm_cast; omega
    simp only [Fintype.card_sum, keys, length]
    push_cast
    linarith
  obtain ⟨p, right, sum⟩ := sums ((number fun i => x (j, i)) - 1)
  obtain ⟨-, odd, same⟩ := numbers fun i => x (j, i)
  refine ⟨bits p, fun present => funext fun i => ?_, fun o => ?_⟩
  · rw [right (mem_image_of_mem _ present)]
    exact (congrArg (digit · _) (by omega)).trans (same (inr i))
  refine (congrFun (spec R c x (⟨c, hc⟩, x) rfl) _).trans <| Eq.trans ?_ <|
    (sum fun m => c (stored m o)).trans (by cases o; exacts [hc _, rfl])
  rw [← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp]
  refine sum_congr rfl fun e _ => if_congr ?_ (by simp only [before, apply_ite c, hc]; rfl) rfl
  simp only [q, index, comp_apply, Equiv.apply_symm_apply]
  omega

/-- An entry is kept if it has the key that was asked for. -/
theorem check (short : Fintype.card Key ≤ 2 ^ 6) (short' : Fintype.card Y ≤ 2 ^ 11) :
    Writes (4 * Fintype.card Y + 4 * Fintype.card Key + 14) 100
      fun _ (_ : Bits W) (x : Bits (Key ⊕ Key ⊕ Y)) o =>
        truth (∀ i, x (inr (inl i)) = x (inl i)) * x (inr (inr o)) := by
  have equal := Gadget.into (Gadget.into
    (Gadget.within (Gadget.bitwise₂ (W := W) fun a b => truth (b = a))
    (Sum.map id inl : Key ⊕ Key → Key ⊕ Key ⊕ Y) (by distinct_qubits) id) (Gadget.all 6 Key short))
    (Gadget.fanOut 11 Y short')
  refine (equal.andThen (Gadget.within (Gadget.bitwise₂ (ι := Y) (· * ·))
    ((fun o => inr (o, ())) ⧺ fun o => inl (inr (inr o))) (by distinct_qubits) id)).keep inr inr_injective
    (by simp only [Fintype.card_unit]; push_cast; linarith) (by norm_num) (fun _ _ _ _ => by simp)
    fun _ _ _ => rfl

end Network

/-- **The shared look-up.** The table is stored on the wires `entry`, and is zero outside the keys `D`. -/
theorem Gadget.sharedLookUp (queries : Fintype.card J = 2 ^ ω) (keys : Fintype.card Key = κ)
    (length : Fintype.card Y = y)
    (sizes : 0 < ω ∧ ω ≤ 27 ∧ μ ≤ 30 ∧ chunks ≤ 2 ^ 30 ∧ κ ≤ 47 ∧ y ≤ 1500)
    (D : Finset (Bits Key)) (room : D.card < chunks * (2 ^ μ - 2 ^ ω))
    (constant : Bit → W) (entry : Bits Key → Y → W) :
    ∃ f : RandomFunction → Bits W → Bits (J × Key) → Bits (J × Y),
      Writes (sharedGates κ y ω μ chunks) 7700 f ∧
      ∀ R c, (∀ b, c (constant b) = b) → (∀ k ∉ D, ∀ o, c (entry k o) = 0) →
        ∀ x j o, f R c x (j, o) = c (entry (fun i => x (j, i)) o) := by
  have pos := Nat.pos_of_lt_mul_right room
  have longer := Nat.lt_of_sub_pos (Nat.pos_of_lt_mul_left room)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 sizes.1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt
    ((Nat.pow_lt_pow_iff_right one_lt_two).1 longer))
  have levels := (Nat.log2_lt (k := 31) pos.ne').2 (by omega)
  obtain ⟨f, gadget, spec⟩ := Network.fetch queries keys length (Nat.add_sub_of_le longer.le)
    (n := chunks.log2 + 1) ⟨Nat.lt_log2_self.le, by have := Nat.log2_self_le pos.ne'; omega⟩ (by omega)
    D room constant entry
  have checks := Gadget.parallel (Network.check (W := W) (Key := Key) (Y := Y) (by omega) (by omega))
    (fun j : J => Sum.map (Prod.mk j) (Prod.mk j)) (by distinct_qubits) fun _ => id
  refine ⟨fun R c x p => truth (∀ i, f R c x (p.1, inl i) = x (p.1, i)) * f R c x (p.1, inr p.2),
    (Gadget.andThen gadget checks).keep inr inr_injective
      (by rw [queries, keys, length]; push_cast; linarith) (by norm_num) (fun _ _ _ _ => rfl)
      fun _ _ _ => by simp, fun R c constants absent x j o => ?_⟩
  obtain ⟨found, right, value⟩ := spec R c constants x j
  simp only [value, elim_inl, elim_inr, comp_apply]
  by_cases same : found = fun i => x (j, i)
  · rw [truth_pos (congrFun same), same, one_mul]
  · rw [truth_neg fun h => same (funext h), absent _ (mt right same), zero_mul]

end ShannonKEM.KEM.Simulation
