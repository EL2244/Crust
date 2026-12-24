import MALowerBound.Census
import MALowerBound.Compression.BinarySearch
import MALowerBound.Compression.Language

/-!
# A circuit for one language in NP is a compressor

Let a function on short inputs be computed slowly, in time polynomial in `s`, with nonadaptive queries to NP. There is a
language in NP such that any circuit for it, at a length that holds the short input, gives a circuit for the function
that is only `O(log s)` times larger. The running time does not matter. This is Step 4 in the proof of Proposition 9.3.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {O : Lang} {α : Type} {e advice : α → Tree} {s κ : α → ℕ}

/-- One test in NP (i) compares a number with the true count, and (ii) given the true count, reveals any bit `j` of the
result. For the first use, `j` is out of range. -/
theorem ByCensus.exists_test {f : ∀ a, Fin (κ a) → Bool} (h : ByCensus O e f) (hκ : PTime e κ) :
    ∃ (count : α → ℕ) (test : α → ℕ → ℕ → Prop), PBound e count ∧
      PIn (ext e fun _ => Binary ℕ × ℕ) (fun p => test p.1 p.2.1.val p.2.2) (NPWith O) ∧
      (∀ a N, test a N (κ a) ↔ N ≤ count a) ∧ ∀ a (j : Fin (κ a)), test a (count a) j ↔ f a j = true := by
  obtain ⟨Run, count, inNP, few, -, run, sound⟩ := h
  obtain ⟨c, hc⟩ := few.le_poly_size
  have short (a : α) : codeLength (count a) ≤ poly c (codeLength (e a)) := (codeLength_eq _).trans_le (hc a)
  have : PTime e e := PTree.self
  refine ⟨count, fun a N j => ∃ N', codeLength N' ≤ poly c (codeLength (e a)) ∧ ∃ y : Fin (κ a) → Bool,
      (N ≤ N' ∧ ∀ i, i.val = j → y i = true) ∧ (e a, N', enc y) ∈ Run,
    few.of_le fun a => by rw [size_enc_nat]; omega, ?_, fun a N => ⟨?_, ?_⟩, fun a j => ⟨?_, ?_⟩⟩
  · exact guess (by ptime) ((PIn.exists_bounded (.guard (by polytime) (inNP.pull _ (show PTime _ _ by ptime)))).mono
      withWitness_withWitness.subset)
  · rintro ⟨N', -, y, ⟨le, -⟩, h⟩
    have := sound a N' _ h
    grind
  · exact fun le => ⟨_, short a, f a, ⟨le, fun i eq => absurd eq i.2.ne⟩, run a⟩
  · rintro ⟨N', -, y, ⟨le, bit⟩, h⟩
    exact enc_injective (sound a N' _ h le).2 ▸ bit j rfl
  · exact fun bit => ⟨_, short a, f a, ⟨le_rfl, fun i eq => Fin.ext eq ▸ bit⟩, run a⟩

variable {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

@[local ptime] theorem btime_ofBits {z : ∀ a, Fin (κ a) → Bool} (hz : PTime e z) :
    BTime e fun a => Nat.ofBits (z a) := by
  have := hz.listed
  simp only [ofBits_eq_sum]
  ptime

open Classical in
/-- The language of such a test has `j` as further advice, and the `ν a` digits of the number as further variables. -/
theorem exists_language_of_test {test : (Σ a, ι a → Bool) → ℕ → ℕ → Prop} (ν : α → ℕ) (hν : PTime (slow advice s) ν)
    (listed : Listed (slow advice s) ι)
    (inNP : PIn (ext (ext (slow advice s) fun a => ι a → Bool) fun _ => Binary ℕ × ℕ)
      (fun p => test p.1 p.2.1.val p.2.2) (NPWith O)) :
    ∃ U ∈ NPWith O, ∀ a j n B t, (advice a).size + 2 * (j + 1) + Nat.card (ι a) + ν a ≤ n →
      InSize B (atLengthPadded U n (s a)) t →
      InSize B (fun v : ι a ⊕ Fin (ν a) → Bool => decide (test ⟨a, v ∘ .inl⟩ (Nat.ofBits (v ∘ .inr)) j)) t := by
  let e := slow (fun p : α × ℕ => enc (advice p.1, p.2)) fun p => s p.1
  have code : PTree e fun p => slow advice s p.1 := PTree.self.fst.fst.node PTree.self.snd
  have : PTime e fun p => p.2 := PTree.self.fst.snd
  have := hν.pull _ code
  have := listed.pull _ code
  obtain ⟨U, hU, circuits⟩ := exists_language (ι := fun p : α × ℕ => ι p.1 ⊕ Fin (ν p.1))
    (test := fun p v => test ⟨p.1, v ∘ .inl⟩ (Nat.ofBits (v ∘ .inr)) p.2) (show Listed e _ by ptime)
    (inNP.pull (e' := ext e fun p => ι p.1 ⊕ Fin (ν p.1) → Bool)
      (fun p => ⟨⟨p.1.1, fun i => p.2 (.inl i)⟩, ⟨Nat.ofBits fun i => p.2 (.inr i)⟩, p.1.2⟩)
      (((code.pull _ ptree_ext).node (show PTime _ _ by ptime)).node (show PTime _ _ by ptime)))
  refine ⟨U, hU, fun a j n B t fits => circuits (a, j) n B t ?_⟩
  change (advice a).size + (enc j).size + 1 + _ ≤ n
  simp only [size_enc_nat, Nat.card_sum, Nat.card_fin]
  omega

/-- **Compression.** A binary search with copies of the circuit finds the count, and one more copy gives each bit of the
result. -/
theorem ByCensus.compress {F : ∀ a, (ι a → Bool) → Fin (κ a) → Bool}
    (h : ByCensus O (ext (slow advice s) fun a => ι a → Bool) fun p => F p.1 p.2)
    (listed : Listed (slow advice s) ι) (hκ : PTime (slow advice s) κ) :
    ∃ U ∈ NPWith O, ∃ c, ∀ a n B t,
      (advice a).size + 2 * (κ a + 1) + Nat.card (ι a) + c * ((s a).log2 + 1) ≤ n → n ≤ s a →
      InSize B (atLengthPadded U n (s a)) t → MapInSize B (F a) ((c * ((s a).log2 + 1) + κ a) * t) := by
  obtain ⟨count, test, few, inNP, compares, reveals⟩ := h.exists_test hκ.weaken
  obtain ⟨most, hmost, le⟩ := few.exists_forall_le (by ptime)
  obtain ⟨c, digits⟩ := exists_few_digits hmost
  have : PTime (slow advice s) s := PTree.self.snd
  obtain ⟨U, hU, copies⟩ := exists_language_of_test (fun a => c * ((s a).log2 + 1)) (by ptime) listed inNP
  refine ⟨U, hU, c, fun a n B t fits short circuit => ?_⟩
  have copy (j : ℕ) (hj : j ≤ κ a) := copies a j n B t (by omega) circuit
  obtain ⟨z, search, found⟩ := binary_search (N := fun x => count ⟨a, x⟩)
    (fun x => (le ⟨a, x⟩).trans_lt (digits a (by omega)))
    ((copy (κ a) le_rfl).congr fun v => by simp [compares ⟨a, v ∘ .inl⟩])
  have result := (MapInSize.pi fun j : Fin (κ a) => copy j j.2.le).comp (keep_input search)
  exact (result.mono (by simp [add_mul])).congr fun x j => by simp [found, reveals ⟨a, x⟩ j]

end MALowerBound
