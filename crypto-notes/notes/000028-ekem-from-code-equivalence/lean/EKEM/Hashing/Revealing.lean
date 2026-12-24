import EKEM.Hashing.Reading

/-! # Tags that reveal their message (Step 2)

The last 66 bytes of a tag are replaced by the message, masked with a random function of the first 206. As long as those
are distinct, the tags are as uniform as before. -/

noncomputable section
namespace EKEM

attribute [local irreducible] first

/-- The pages `T`, with other last 66 bytes of the tags. -/
def withTails (T : Pair → Page) (v : Pair × Fin 528 → Bool) (p : Pair) : Page :=
  ((T p).coins, ((T p).tag.1, fun i => v (p, i)), (T p).key)

def revealing (f : Hash) (T : Pair → Page) : Pair → Page :=
  withTails T fun q => q.1.2 q.2 ^^ f (q.1.1.toList ++ (T q.1).tag.1.toList) q.2

theorem revealingTags_withPages (f base : Hash) (T : Pair → Page) :
    revealingTags f (withPages base T) = withPages base (revealing f T) := by
  funext x i
  rw [revealingTags]
  split_ifs with h
  · obtain ⟨isTag, low, high⟩ := h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le low
    rw [← toList_pairAt] at isTag
    have head : first 1648 (withPages base T x) = (T (pairAt x)).tag.1.toList :=
      Chunk.first_eq_toList fun j => by rw [← withPages_head base, ← isTag]
    rw [head, Nat.add_sub_cancel_left, slice, ← Chunk.toList_of]
    have tail := withPages_tail base (revealing f T) (pairAt x) ⟨i, by omega⟩
    rw [← isTag] at tail
    refine Eq.trans ?_ tail.symm
    simp only [revealing, withTails, Page.tag, pairAt, Chunk.of]
  · obtain ⟨p, s, rfl, rfl⟩ | outside := withPages_cases base x i
    · rw [withPages_position, withPages_position]
      rw [← toList_pairAt, Slot.pairAt_position] at h
      cases s with
      | tail j => simp only [Slot.position, true_and] at h; omega
      | _ => rfl
    · rw [outside, outside]

theorem ex_revealing {T : Pair → Page} (distinct : ∀ id, DistinctTags T id) (φ : (Pair → Page) → ℝ) :
    (randomOracle maxQuery).ex (fun f => φ (revealing f T)) = (unif _).ex fun v => φ (withTails T v) := by
  have xor : Function.Involutive fun (v : Pair × Fin 528 → Bool) q => q.1.2 q.2 ^^ v q := fun v => by simp
  rw [← ex_unif_comp (law_bijective xor.bijective)]
  refine ex_read (e := fun q : Pair × Fin 528 => (q.1.1.toList ++ (T q.1).tag.1.toList, q.2.val)) ?_ (fun q => ?_)
    fun v => φ (withTails T fun q => q.1.2 q.2 ^^ v q)
  · rintro ⟨⟨id, m⟩, i⟩ ⟨⟨id', m'⟩, i'⟩ h
    obtain ⟨ids, heads⟩ := List.append_inj (congrArg Prod.fst h) (by simp)
    obtain rfl : id = id' := Chunk.toList_inj.1 ids
    rw [distinct id (a₁ := m) (Chunk.toList_inj.1 heads), show i = i' from Fin.ext (congrArg Prod.snd h)]
  · simp only [List.length_append, Chunk.length_toList, maxQuery_def]
    omega

/-- The message of a ciphertext can be read off its tag. -/
theorem PublicKey.Honest.extract_eq {base f : Hash} {T : Pair → Page} {pk : PublicKey} (h : pk.Honest base)
    {K : Message}
    {ct : List Bool} (eq : pk.encryptOn base K (revealing f T (pk.pair base K)) = some ct) :
    encodeMessage K = extract f (keyId base pk) ct := by
  have head : slice bodyLength 1648 ct = (T (pk.pair base K)).tag.1.toList :=
    (Chunk.toList_of _).symm.trans (congrArg _ (h.headOf_eq eq).symm)
  rw [← pk.toList_pair_snd base K, ← pk.toList_pair_fst base K, extract, head]
  refine (Chunk.first_eq_toList fun i => ?_).symm
  rw [h.padded_tag eq, Tag.toList, padded_append, Chunk.length_toList, ite_eq_right (by omega), Nat.add_sub_cancel_left,
    Chunk.padded_toList _ i.2]
  simp [revealing, withTails]

end EKEM
