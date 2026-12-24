import Superquadratic.Messages.Elimination
/-!
# Short messages about seven tables (Lemma 12.1)

The messages are removed one at a time, beginning with those whose senders see the most indices. Each is replaced by
messages that see fewer indices and are at most quadratically longer. After three squarings, what remains is a summary of
the tables in about Q⁸ bits. This is the source of the eighth root in the exponent 2 + 1/56.

The definitions are in `Messages/Outcomes.lean`.
-/
namespace Superquadratic

/-- Two lengths that are allowed for more than e indices multiply to a length that is allowed for e indices. -/
private theorem length_mul_le {K Q d d' e : ℕ} (hK : 0 < K) (hQ : 0 < Q) (lt : e < d) (lt' : e < d') (le : d ≤ 3) :
    K * Q ^ 2 ^ (3 - d) * Q ^ 2 ^ (3 - d') ≤ (K * Q) ^ 2 ^ (3 - e) := by
  have exponent : 2 ^ (3 - d) + 2 ^ (3 - d') ≤ 2 ^ (3 - e) := by
    rw [show 3 - e = 2 - e + 1 by omega, pow_succ, mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega))
  rw [mul_assoc, ← pow_add, mul_pow]
  exact Nat.mul_le_mul (Nat.le_self_pow (Nat.two_pow_pos _).ne' _) (Nat.pow_le_pow_right hQ exponent)

/-- **Step 2: a simpler family.** For a sample K times as long as M, the lists see fewer indices than M does and are
KQ-bounded. -/
theorem Message.exists_lists {ι G : Type} [Fintype G] {K Q : ℕ} (M : Message ι G) (𝓜 : Finset (Message ι G))
    (sample : Fin (K * Q ^ 2 ^ (3 - M.sees.card)) → Fin 7 → ι) (hK : 0 < K) (hQ : 0 < Q)
    (words : Fintype.card G ^ 7 ≤ 2 ^ Q) (pos : 0 < M.sees.card) (le : M.sees.card ≤ 3)
    (bounded : ∀ M₁ ∈ 𝓜, M₁.sees.card ≤ M.sees.card ∧ M₁.Bounded Q) :
    ∃ lists : Finset (Message ι G), lists.card ≤ 𝓜.card + 1 ∧ .sampledEntries sample ∈ lists ∧
      (∀ M₁ ∈ 𝓜, ¬M₁.sees ⊆ M.sees → M₁.sampled M.sees sample ∈ lists) ∧
      ∀ M' ∈ lists, M'.sees.card < M.sees.card ∧ M'.Bounded (K * Q) := by
  classical
  refine ⟨insert (.sampledEntries sample) ((𝓜.filter (¬·.sees ⊆ M.sees)).image (.sampled M.sees sample)),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_filter_le _ _))),
    Finset.mem_insert_self _ _,
    fun M₁ mem sub => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem, sub⟩)), ?_⟩
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  rintro _ (rfl | ⟨M₁, ⟨mem, sub⟩, rfl⟩)
  · refine ⟨pos, (HasBits.pi (ℓ := Q) fun _ => .of_card _ (by simpa using words)).mono ?_⟩
    simpa [sampledEntries] using length_mul_le (d' := 3) hK hQ pos (by omega) le
  · have fewer : (M.sees ∩ M₁.sees).card < M₁.sees.card :=
      Finset.card_lt_card ⟨Finset.inter_subset_right, fun h => sub (h.trans Finset.inter_subset_left)⟩
    have fewer' := fewer.trans_le (bounded M₁ mem).1
    refine ⟨fewer', (HasBits.pi fun k => (bounded M₁ mem).2.comp (redraw M.sees · (sample k))).mono ?_⟩
    rw [Fintype.card_fin]
    exact length_mul_le hK hQ fewer' fewer le

/-- Lemma 12.1 holds with the constant C for all families of at most k messages whose senders see at most d indices, and
of which at most n see exactly d. -/
def IsMessageConstant (d n k C : ℕ) : Prop :=
  ∀ (ι G : Type) [Fintype ι] [AddGroup ι] [Fintype G] [Nonempty G] (Q : ℕ) (𝓜 : Finset (Message ι G))
    (A : Set (Outcome ι G)), 0 < Q → Fintype.card G ^ 7 ≤ 2 ^ Q → C * Q ^ 8 ≤ Fintype.card ι →
    (unif (Outcome ι G)).pr (· ∉ A) ≤ 1 / C → 𝓜.card ≤ k → (∀ M ∈ 𝓜, M.sees.card ≤ d ∧ M.Bounded Q) →
    (𝓜.filter (·.sees.card = d)).card ≤ n → Determinable 𝓜 A

namespace IsMessageConstant
variable {d n k C : ℕ}

theorem blind : IsMessageConstant 0 n k (28 ^ 3 * (k + 1)) := by
  intro ι G _ _ _ _ Q 𝓜 A hQ _ long likely card bounded _
  refine determinable_of_blind (fun M h => Finset.card_eq_zero.1 (Nat.le_zero.1 (bounded M h).1))
    (fun M h => (bounded M h).2) (le_trans ?_ long) (likely.trans ?_)
  · rw [mul_assoc, add_one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ card) (Nat.pow_pos hQ))
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 14 ≤ 28 ^ 3 * (k + 1)))

theorem of_fewer_indices (h : IsMessageConstant d k k C) : IsMessageConstant (d + 1) 0 k C := by
  intro ι G _ _ _ _ Q 𝓜 A hQ words long likely card bounded none
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at none
  exact h ι G Q 𝓜 A hQ words long likely card
    (fun M mem => (bounded M mem).imp_left fun le => Nat.le_of_lt_succ (le.lt_of_ne (none mem)))
    ((Finset.card_filter_le _ _).trans card)

/-- The three steps, which remove one of the messages that see the most indices. -/
theorem succ (h : IsMessageConstant d n (2 * k) C) (hC : 0 < C) (pos : 0 < d) (le : d ≤ 3) :
    IsMessageConstant d (n + 1) k (2 * C * (2 * (4 * C) ^ 3) ^ 8) := by
  classical
  intro ι G _ _ _ _ Q 𝓜 A hQ words long likely card bounded top
  generalize K_def : 2 * (4 * C) ^ 3 = K at long likely
  have hK : 0 < K := K_def ▸ by positivity
  have hKQ : Q ≤ K * Q := Nat.le_mul_of_pos_left _ hK
  replace long : C * (K * Q) ^ 8 ≤ Fintype.card ι :=
    le_trans (by rw [mul_pow, ← mul_assoc]; gcongr; omega) long
  replace likely : (unif (Outcome ι G)).pr (· ∉ A) + 2 / (4 * C : ℕ) ≤ 1 / C :=
    calc _ ≤ 1 / (2 * C : ℝ) + 2 / (4 * C : ℕ) := add_le_add (likely.trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)))) le_rfl
      _ = 1 / C := by push_cast; field_simp; norm_num
  by_cases none : ∀ M ∈ 𝓜, M.sees.card ≠ d
  · exact h ι G Q 𝓜 A hQ words (le_trans (by gcongr) long) (le_of_add_le_of_nonneg_left likely (by positivity))
      (by omega) bounded (by rw [Finset.filter_false_of_mem none]; exact Nat.zero_le _)
  obtain ⟨M, mem, rfl⟩ : ∃ M ∈ 𝓜, M.sees.card = d := by simpa using none
  have others (M₁) (h : M₁ ∈ 𝓜.erase M) := bounded M₁ (Finset.mem_of_mem_erase h)
  have many : (4 * C) ^ 3 * (Q ^ 2 ^ (3 - M.sees.card) + 1) ≤ K * Q ^ 2 ^ (3 - M.sees.card) := by
    rw [← K_def, mul_comm 2, mul_assoc, two_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_pos hQ) _)
  obtain ⟨sample, best, fits⟩ := M.exists_substitute (𝓜.erase M) A (bounded M mem).2 (by omega) many
  obtain ⟨lists, few, entries, sampled, simpler⟩ := M.exists_lists (𝓜.erase M) sample hK hQ words pos le others
  rw [← Finset.insert_erase mem, Finset.coe_insert]
  refine Determinable.restore (sample := sample) (best := best)
    (h ι G (K * Q) (𝓜.erase M ∪ lists) _ (hQ.trans_le hKQ) (words.trans (Nat.pow_le_pow_right two_pos hKQ)) long
      (fits.trans likely) ?card ?bounded ?top)
    (fun _ => Finset.mem_union_left _) (Finset.mem_union_right _ entries)
    fun M₁ mem sub => Finset.mem_union_right _ (sampled M₁ mem sub)
  case card =>
    have := Finset.card_erase_add_one mem
    exact (Finset.card_union_le _ _).trans (by omega)
  case bounded =>
    intro M' mem
    rcases Finset.mem_union.1 mem with mem | mem
    · exact (others M' mem).imp_right (HasBits.mono · (Nat.pow_le_pow_left hKQ _))
    · exact (simpler M' mem).imp_left le_of_lt
  case top =>
    rw [Finset.filter_union, Finset.filter_false_of_mem fun M' mem => (simpler M' mem).1.ne, Finset.union_empty,
      Finset.filter_erase, Finset.card_erase_of_mem (by simpa using mem)]
    omega

theorem exists_constant (le : d ≤ 3) (n k : ℕ) : ∃ C > 0, IsMessageConstant d n k C := by
  induction d generalizing n k with
  | zero => exact ⟨_, by positivity, blind⟩
  | succ d fewer_indices =>
    induction n generalizing k with
    | zero => exact (fewer_indices (by omega) k k).imp fun _ => And.imp_right of_fewer_indices
    | succ n fewer_messages =>
      obtain ⟨C, hC, h⟩ := fewer_messages (2 * k)
      exact ⟨_, by positivity, h.succ hC d.succ_pos le⟩

end IsMessageConstant

/-- **Lemma 12.1.** Let a fixed number of senders each see at most three indices and send Q-bounded messages. If the tables
are much longer than Q⁸ and almost all outcomes are good, then some set of good outcomes selects most vectors of entries,
and on it each message is a function of the entries whose indices its sender sees. -/
theorem short_messages (Sender : Type) [Fintype Sender] : ∃ C : ℕ, 0 < C ∧
    ∀ (ι G : Type) [Fintype ι] [AddGroup ι] [Fintype G] [Nonempty G] (Q : ℕ) (M : Sender → Message ι G)
      (A : Set (Outcome ι G)), 0 < Q → Fintype.card G ^ 7 ≤ 2 ^ Q → C * Q ^ 8 ≤ Fintype.card ι →
      (unif (Outcome ι G)).pr (· ∉ A) ≤ 1 / C → (∀ p, (M p).sees.card ≤ 3 ∧ (M p).Bounded Q) →
      ∃ B ⊆ A, SelectsMost B ∧ ∀ p, (M p).DeterminedOn B := by
  classical
  obtain ⟨C, hC, h⟩ := IsMessageConstant.exists_constant le_rfl (Fintype.card Sender) (Fintype.card Sender)
  refine ⟨C, hC, fun ι G _ _ _ _ Q M A hQ words long likely bounded => ?_⟩
  obtain ⟨B, good, most, determined⟩ := h ι G Q (Finset.univ.image M) A hQ words long likely Finset.card_image_le
    (by simpa using bounded) ((Finset.card_filter_le _ _).trans Finset.card_image_le)
  exact ⟨B, good, most, fun p => determined _ (by simp)⟩

end Superquadratic
