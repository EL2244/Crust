import RamLinearTime.Certificate.Counting
import RamLinearTime.Certificate.Network

/-!
# Random labels even out the messages

This is Lemma 5.4 at one node of the tree. Whatever the reader labels are, as long as none is too common, random writer labels make the
messages about equally long. We measure this by the number of pairs of packets in the same message, so that a mean is all that has to be
computed. The labels are not fully independent. We deal the blocks into hands with one block for each label, and shift the labels of
each hand at random. Then every label is equally common, with no need for a tail bound.
-/

namespace RamLinearTime

open Finset

/-- There are `A` blocks, every packet goes forward in time, and no block sends or receives more than `D` packets. -/
structure Network.Sparse (G : Network) (A D : ℕ) : Prop where
  forward : ∀ e ∈ G.packets, G.writer e < G.reader e
  reader_lt : ∀ e ∈ G.packets, G.reader e < A
  sends : ∀ p, #{e ∈ G.packets | G.writer e = p} ≤ D
  receives : ∀ q, #{e ∈ G.packets | G.reader e = q} ≤ D

namespace Network.Sparse

variable {G : Network} {A D : ℕ} (h : G.Sparse A D)
include h

theorem writer_lt (e : ℕ) (he : e ∈ G.packets) : G.writer e < A := (h.forward e he).trans (h.reader_lt e he)

theorem card_reader_mem (S : Finset ℕ) : #{e ∈ G.packets | G.reader e ∈ S} ≤ #S * D :=
  (sum_card_fiberwise_eq_card_filter ..).ge.trans (sum_le_card_nsmul _ _ _ fun _ _ => h.receives _)

theorem card_packets : #G.packets ≤ A * D := by
  simpa [filter_true_of_mem h.reader_lt] using h.card_reader_mem (range A)

end Network.Sparse

namespace Certificate

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {A D : ℕ}

/-- No label has more than its share of the `A` blocks. -/
def Balanced (A : ℕ) (label : ℕ → Γ) : Prop := ∀ s, #{p ∈ range A | label p = s} * Fintype.card Γ ≤ A

/-- One letter of a balanced label is a balanced label. -/
theorem Balanced.letter {k : ℕ} {label : ℕ → Fin k → Γ} (h : Balanced A label) (i : Fin k) : Balanced A (label · i) := by
  intro c
  let S : Finset (Fin k → Γ) := {r | r i = c}
  have few : #S * Fintype.card Γ ≤ Fintype.card (Fin k → Γ) := card_mul_le_of_determined S i (by simp +contextual [S])
  have sum : #{p ∈ range A | label p i = c} = ∑ r ∈ S, #{p ∈ range A | label p = r} := by
    simp [sum_card_fiberwise_eq_card_filter, S]
  refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos_iff.2 ⟨label 0⟩)
  calc _ = (∑ r ∈ S, #{p ∈ range A | label p = r} * Fintype.card (Fin k → Γ)) * Fintype.card Γ := by
        rw [← sum_mul, ← sum, mul_right_comm]
    _ ≤ #S * A * Fintype.card Γ := Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ _ fun r _ => h r)
    _ ≤ _ := by rw [mul_comm #S, mul_assoc]; exact Nat.mul_le_mul_left _ few

variable [AddCommGroup Γ]

/-- A random balanced labelling, under which two blocks have the same label with probability at most `1 / |Γ|`. -/
theorem exists_random_labels (n : ℕ) [NeZero n] : ∃ label : (Fin n → Γ) → ℕ → Γ,
    (∀ g, Balanced (n * Fintype.card Γ) (label g)) ∧ ∀ p < n * Fintype.card Γ, ∀ q < n * Fintype.card Γ, p ≠ q →
      #{g | label g p = label g q} * Fintype.card Γ ≤ Fintype.card (Fin n → Γ) := by
  let hand (p : ℕ) : Fin n := .ofNat n p
  let card (p : ℕ) : Γ := (Fintype.equivFin Γ).symm ⟨p / n % _, Nat.mod_lt _ Fintype.card_pos⟩
  have dealt {p q : ℕ} (hp : p < n * Fintype.card Γ) (hq : q < n * Fintype.card Γ) (same : hand p = hand q) (eq : card p = card q) :
      p = q := by
    have low : p % n = q % n := congrArg Fin.val same
    have high : p / n = q / n := by
      simpa [card, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hq)] using eq
    rw [← Nat.div_add_mod p n, low, high, Nat.div_add_mod]
  refine ⟨fun g p => card p + g (hand p), fun g s => Nat.mul_le_mul_right _ ?_, fun p hp q hq ne => ?_⟩
  · refine (card_le_card_of_injOn (t := univ) hand (fun _ _ => mem_univ _) fun p hp q hq same => ?_).trans (by simp)
    simp only [mem_coe, mem_filter, mem_range] at hp hq
    exact dealt hp.1 hq.1 same (by simpa [same] using hp.2.trans hq.2.symm)
  · refine card_mul_le_of_determined _ (hand p) fun g hg g' hg' others => ?_
    simp only [mem_filter, mem_univ, true_and] at hg hg'
    have apart : hand q ≠ hand p := fun same => ne (dealt hp hq same.symm (by simpa [same] using hg))
    exact add_left_cancel (a := card p) (by rw [hg, hg', others _ apart])

/-- Some balanced labelling does as well as the mean on a given family of pairs of blocks. -/
theorem exists_labels {ι : Type} (pos : 0 < A) (dvd : Fintype.card Γ ∣ A) (pairs : Finset ι) (p q : ι → ℕ)
    (h : ∀ x ∈ pairs, p x < A ∧ q x < A ∧ p x ≠ q x) :
    ∃ label : ℕ → Γ, Balanced A label ∧ #{x ∈ pairs | label (p x) = label (q x)} * Fintype.card Γ ≤ #pairs := by
  obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  have : NeZero n := ⟨by rintro rfl; simp at pos⟩
  obtain ⟨label, balanced, rare⟩ := exists_random_labels (Γ := Γ) n
  have mean : ∑ g, #{x ∈ pairs | label g (p x) = label g (q x)} * Fintype.card Γ ≤ ∑ _g : Fin n → Γ, #pairs :=
    calc _ = ∑ x ∈ pairs, #{g | label g (p x) = label g (q x)} * Fintype.card Γ := by
          simp only [← sum_mul, card_filter]; rw [sum_comm]
      _ ≤ #pairs * Fintype.card (Fin n → Γ) := sum_le_card_nsmul _ _ _ fun x hx => rare _ (h x hx).1 _ (h x hx).2.1 (h x hx).2.2
      _ = _ := by simp [mul_comm]
  obtain ⟨g, -, good⟩ := exists_le_of_sum_le univ_nonempty mean
  exact ⟨label g, balanced g, good⟩

/-- **Lemma 5.4, at one node.** If there are as many blocks as messages, then some writer labels spread the packets over the `|Γ|²`
messages nearly as evenly as `A D` packets can be spread. -/
theorem exists_writer_labels {G : Network} (sparse : G.Sparse A D) (pos : 0 < A) (many : Fintype.card Γ ^ 2 ∣ A) {rd : ℕ → Γ}
    (balanced : Balanced A rd) : ∃ wr : ℕ → Γ, Balanced A wr ∧
      Fintype.card Γ ^ 2 * #(collisions G.packets fun e => (wr (G.writer e), rd (G.reader e))) ≤ 2 * (A * D) ^ 2 := by
  have dvd : Fintype.card Γ ∣ A := (dvd_pow_self _ two_ne_zero).trans many
  let sameReaders := collisions G.packets fun e => rd (G.reader e)
  let risky := {x ∈ sameReaders | G.writer x.2 ≠ G.writer x.1}
  obtain ⟨wr, balanced', unlucky⟩ := exists_labels pos dvd risky (fun x => G.writer x.2) (fun x => G.writer x.1) fun x hx =>
    have mem := (mem_collisions.1 (mem_filter.1 hx).1).1
    ⟨sparse.writer_lt _ mem.2, sparse.writer_lt _ mem.1, (mem_filter.1 hx).2⟩
  refine ⟨wr, balanced', ?_⟩
  -- Two packets of one message have the same writer, or else they are a risky pair whose writers drew the same label.
  have split : #(collisions G.packets fun e => (wr (G.writer e), rd (G.reader e))) ≤
      #(collisions G.packets G.writer) + #{x ∈ risky | wr (G.writer x.2) = wr (G.writer x.1)} := by
    refine (card_le_card fun x => ?_).trans (card_union_le ..)
    simp only [risky, sameReaders, mem_union, mem_filter, mem_collisions, Prod.mk.injEq]
    tauto
  have sameWriter : #(collisions G.packets G.writer) ≤ A * D * D :=
    (card_collisions_le sparse.sends).trans (Nat.mul_le_mul_right _ sparse.card_packets)
  have fewRisky : #risky ≤ A * D * (A / Fintype.card Γ * D) := by
    refine (card_filter_le ..).trans ((card_collisions_le fun s => ?_).trans (Nat.mul_le_mul_right _ sparse.card_packets))
    refine le_trans (card_le_card fun e he => ?_) ((sparse.card_reader_mem {p ∈ range A | rd p = s}).trans
      (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le Fintype.card_pos).2 (balanced s))))
    simp only [mem_filter, mem_range] at he ⊢
    exact ⟨he.1, sparse.reader_lt e he.1, he.2⟩
  calc _ ≤ Fintype.card Γ ^ 2 * #(collisions G.packets G.writer) +
        #{x ∈ risky | wr (G.writer x.2) = wr (G.writer x.1)} * Fintype.card Γ * Fintype.card Γ :=
        (Nat.mul_le_mul_left _ split).trans_eq (by ring)
    _ ≤ A * (A * D * D) + A * D * (A / Fintype.card Γ * D) * Fintype.card Γ :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_dvd pos many) sameWriter) (Nat.mul_le_mul_right _ (unlucky.trans fewRisky))
    _ = (A + A / Fintype.card Γ * Fintype.card Γ) * (A * D * D) := by ring
    _ = _ := by rw [Nat.div_mul_cancel dvd]; ring

end Certificate

end RamLinearTime
