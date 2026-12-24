import RamLinearTime.Certificate.Labels
import RamLinearTime.Certificate.Orbits

/-!
# The recursion through the phases

To rerun the readers with the label `s`, a test reruns the writers that share a letter with `s`. These come in `k` groups, one for each
position. A letter is a label in its own right, so each group poses the original problem again, with one phase less. For a fixed
number of phases, the recursion multiplies the number of XORs by a polynomial in `k`, against a saving that is exponential (Section 2.2,
Construction 6.1). The paper's tree appears here only as the tree of an induction.
-/

namespace RamLinearTime.Certificate

open Finset

variable {G : Network} {A D a h : ℕ} {phase : ℕ → ℕ} {xors xors' : Finset (Finset ℕ)} {S S' : Finset ℕ}

/-- The packets between two blocks of the same phase are listed. -/
def listed (G : Network) (phase : ℕ → ℕ) : Finset (Finset ℕ) :=
  {e ∈ G.packets | phase (G.writer e) = phase (G.reader e)}.image ({·})

/-- The XORs are XORs of packets, with at most `K` terms each. -/
def HasTerms (G : Network) (K : ℕ) (xors : Finset (Finset ℕ)) : Prop := ∀ X ∈ xors, X ⊆ G.packets ∧ #X ≤ K

/-- Someone who reruns `S` obtains the packet `e` in time for its reader. This is what `Network.Replayable` asks of each packet. -/
def Obtains (G : Network) (xors : Finset (Finset ℕ)) (S : Finset ℕ) (e : ℕ) : Prop :=
  G.writer e ∈ S ∨ ∃ X ∈ xors, e ∈ X ∧ ∀ f ∈ X, f ≠ e → G.writer f ∈ S ∧ G.writer f < G.reader e

theorem Obtains.mono {e : ℕ} (h : Obtains G xors S e) (more : xors ⊆ xors') (larger : S ⊆ S') : Obtains G xors' S' e :=
  h.imp (larger ·) fun ⟨X, hX, he, others⟩ => ⟨X, more hX, he, fun f hf ne => (others f hf ne).imp_left (larger ·)⟩

/-- A network with `A` blocks and degrees at most `D`, whose blocks are grouped into `a` consecutive phases. -/
structure Phased (G : Network) (A D a : ℕ) (phase : ℕ → ℕ) : Prop extends G.Sparse A D where
  pos : 0 < A
  mono : Monotone phase
  phase_lt : ∀ p < A, phase p < a

/-- **One node of the tree,** with labels of `k = 2 h` letters. A few XORs let every block obtain its packets from the writers of earlier
phases whose label shares a letter with its own. -/
theorem exists_node (net : Phased G A D a phase) {Γ : Type} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    (many : Fintype.card (Fin (2 * h) → Γ) ^ 2 ∣ A) {rd : ℕ → Fin (2 * h) → Γ} (balanced : Balanced A rd) :
    ∃ (wr : ℕ → Fin (2 * h) → Γ) (xors : Finset (Finset ℕ)), Balanced A wr ∧ HasTerms G (2 ^ (2 * h)) xors ∧
      #xors * 2 ^ h ≤ a * (2 * (A * D)) ∧ ∀ e ∈ G.packets, ∀ S,
        (∀ p < A, phase p < phase (G.reader e) → Share (wr p) (rd (G.reader e)) → p ∈ S) → Obtains G (listed G phase ∪ xors) S e := by
  obtain ⟨wr, balanced', even⟩ := exists_writer_labels net.toSparse net.pos many balanced
  let message (e : ℕ) : Message Γ (2 * h) := (wr (G.writer e), rd (G.reader e))
  -- The readers of each phase `j` have XORs of their own, whose terms come from earlier phases.
  let into (j : ℕ) := {e ∈ G.packets | phase (G.writer e) < j ∧ phase (G.reader e) = j}
  have short (j : ℕ) : #(codedMessages (into j) message) * 2 ^ h ≤ 2 * (A * D) := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    calc _ = 2 ^ (2 * h) * #(codedMessages (into j) message) ^ 2 := by ring
      _ ≤ 2 * (A * D) ^ 2 :=
        card_codedMessages_sq.trans ((Nat.mul_le_mul_left _ (card_le_card (collisions_mono (filter_subset ..)))).trans even)
      _ ≤ _ := by rw [mul_pow 2]; exact Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨wr, (range a).biUnion fun j => codedMessages (into j) message, balanced', fun X hX => ?_,
    (card_biUnion_mul_le short).trans (by rw [card_range]), fun e he S rerun => ?_⟩
  · obtain ⟨j, -, hX⟩ := mem_biUnion.1 hX
    exact (terms_codedMessages hX).imp_left (·.trans (filter_subset ..))
  rcases (net.mono (net.forward e he).le).eq_or_lt with same | earlier
  · exact .inr ⟨{e}, mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨he, same⟩)), by simp⟩
  by_cases share : Share (wr (G.writer e)) (rd (G.reader e))
  · exact .inl (rerun _ (net.writer_lt e he) earlier share)
  obtain ⟨X, hX, mem, leftovers⟩ :=
    exists_codedMessage (packets := into (phase (G.reader e))) (message := message) (mem_filter.2 ⟨he, earlier, rfl⟩) share
  refine .inr ⟨X, mem_union_right _ (mem_biUnion.2 ⟨_, mem_range.2 (net.phase_lt _ (net.reader_lt e he)), hX⟩), mem, fun f hf ne => ?_⟩
  obtain ⟨packet, earlier, -⟩ := mem_filter.1 ((terms_codedMessages hX).1 hf)
  exact ⟨rerun _ (net.writer_lt f packet) earlier (leftovers f hf ne), net.mono.reflect_lt earlier⟩

/-- **A tree of depth `J`,** whose smallest alphabet has `q` letters. It lets a test rerun all the blocks of the first `J` phases that have
a given label. Each of its nodes adds the XORs of `exists_node`, and at most a fraction `1 / q` of the blocks. -/
theorem exists_tree (net : Phased G A D a phase) (pos : 0 < h) (q : ℕ) [NeZero q] (J : ℕ) {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (size : Fintype.card Γ = q ^ (2 * h) ^ J) (many : Fintype.card Γ ^ 2 ∣ A) {rd : ℕ → Γ} (balanced : Balanced A rd) :
    ∃ xors, HasTerms G (2 ^ (2 * h)) xors ∧ #xors * 2 ^ h ≤ (2 * h + 1) ^ J * (a * (2 * (A * D))) ∧
      ∀ s, ∃ S, G.Replayable (listed G phase ∪ xors) S ∧ #S * q ≤ (2 * h + 1) ^ J * A ∧ ∀ p < A, phase p < J → rd p = s → p ∈ S := by
  induction J generalizing Γ with
  | zero => exact ⟨∅, by simp [HasTerms], by simp, fun _ => ⟨∅, by simp [Network.Replayable], by simp, by simp⟩⟩
  | succ J ih =>
    -- Spell the labels with `2 h` letters of the next smaller alphabet.
    let Letter := ZMod (q ^ (2 * h) ^ J)
    have spelled : Fintype.card Γ = Fintype.card (Fin (2 * h) → Letter) := by
      rw [size, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ, pow_mul]
    have spell := Fintype.equivOfCardEq spelled
    obtain ⟨wr, own, balanced', terms, short, obtains⟩ := exists_node net (spelled ▸ many) (rd := fun p => spell (rd p))
      fun s => by simpa only [← spelled, Equiv.eq_symm_apply] using balanced (spell.symm s)
    -- The `i`th letter of the writer label is the reader label of the `i`th child.
    have smaller : Fintype.card Letter ∣ Fintype.card Γ := by
      rw [spelled, Fintype.card_fun, Fintype.card_fin]
      exact dvd_pow_self _ (by omega)
    choose below terms' short' rerun replayable few covers using
      fun i => ih (Γ := Letter) (ZMod.card _) ((pow_dvd_pow_of_dvd smaller 2).trans many) (balanced'.letter i)
    refine ⟨own ∪ univ.biUnion below, fun X hX => ?_, card_tree_mul_le short short', fun s => ?_⟩
    · exact (mem_union.1 hX).elim (terms X) fun hX => (mem_biUnion.1 hX).elim fun i hX => terms' i X hX.2
    let readers := {p ∈ {p ∈ range A | rd p = s} | phase p ≤ J}
    have rare : #readers * q ≤ A :=
      (Nat.mul_le_mul (card_filter_le ..) (size ▸ Nat.le_self_pow (by positivity) q)).trans (balanced s)
    have child (i : Fin (2 * h)) : rerun i (spell s i) ⊆ readers ∪ univ.biUnion fun i => rerun i (spell s i) :=
      (subset_biUnion_of_mem (fun i => rerun i (spell s i)) (mem_univ i)).trans subset_union_right
    refine ⟨readers ∪ univ.biUnion fun i => rerun i (spell s i), fun e he mem => ?_, card_tree_mul_le rare fun i => few i _,
      fun p lt early eq => mem_union_left _ (by simp [readers, lt, eq, Nat.le_of_lt_succ early])⟩
    rcases mem_union.1 mem with mem | mem
    · obtain ⟨⟨-, rfl⟩, early⟩ : (G.reader e < A ∧ rd (G.reader e) = s) ∧ phase (G.reader e) ≤ J := by simpa [readers] using mem
      exact (obtains e he _ fun p lt earlier ⟨i, eq⟩ => child i (covers i _ p lt (by omega) eq)).mono
        (union_subset_union_right subset_union_left) subset_rfl
    · obtain ⟨i, -, mem⟩ := mem_biUnion.1 mem
      exact Obtains.mono (replayable i _ e he mem)
        (union_subset_union_right ((subset_biUnion_of_mem below (mem_univ i)).trans subset_union_right)) (child i)

/-! ## The choice of parameters -/

theorem sq_le_two_pow (large : 16 ≤ a) : 24 * a ^ 2 ≤ 2 ^ a := by
  induction a, large using Nat.le_induction with
  | base => norm_num
  | succ a large ih => rw [pow_succ 2]; nlinarith

/-- **The main point.** At `k = 2 a²` the size of the tree is far below the saving `2 ^ (k / 2)`. Compare (5.3). -/
theorem tree_le_saving (large : 16 ≤ a) : (2 * a ^ 2 + 1) ^ a * (6 * a ^ 2) ≤ 2 ^ a ^ 2 := by
  have := sq_le_two_pow large
  have : 0 < a ^ 2 := by positivity
  calc _ ≤ (2 * a ^ 2 + 1) ^ a * 2 ^ a := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (2 ^ a) ^ a := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [sq, pow_mul]

/-- **The coding scheme.** Let there be `a` phases and `2 ^ 2 ^ 2 ^ a` blocks, and list the packets within a phase. There may be `A D`
packets, but `A D / a` XORs suffice to replay any block by rerunning a fraction `1 / (a K)` of the blocks, where `K` bounds the number of
terms of an XOR. -/
theorem exists_xors (net : Phased G A D a phase) (large : 16 ≤ a) (blocks : A = 2 ^ 2 ^ 2 ^ a) :
    ∃ xors K, 0 < K ∧ HasTerms G K (listed G phase ∪ xors) ∧ #xors * a ≤ A * D ∧
      ∀ p, ∃ S, (p < A → p ∈ S) ∧ G.Replayable (listed G phase ∪ xors) S ∧ #S * K * a ≤ A := by
  have saving := tree_le_saving large
  have square : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  let Γ := ZMod ((2 ^ (3 * a ^ 2)) ^ (2 * a ^ 2) ^ a)
  have many : Fintype.card Γ ^ 2 ∣ A := by
    rw [blocks, ZMod.card, ← pow_mul, ← pow_mul]
    refine pow_dvd_pow 2 ?_
    calc _ = (2 * a ^ 2) ^ a * (6 * a ^ 2) := by ring
      _ ≤ 2 ^ a ^ 2 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) a)).trans saving
      _ ≤ 2 ^ 2 ^ a := Nat.pow_le_pow_right Nat.two_pos (by have := sq_le_two_pow large; omega)
  obtain ⟨rd, balanced, -⟩ := exists_labels (Γ := Γ) net.pos ((dvd_pow_self _ two_ne_zero).trans many) (∅ : Finset ℕ) id id (by simp)
  obtain ⟨xors, terms, short, tests⟩ := exists_tree net (h := a ^ 2) (by omega) (2 ^ (3 * a ^ 2)) a (ZMod.card _) many balanced
  generalize (2 * a ^ 2 + 1) ^ a = nodes at saving short tests
  refine ⟨xors, 2 ^ (2 * a ^ 2), Nat.two_pow_pos _, fun X hX => (mem_union.1 hX).elim (fun hX => ?_) (terms X), ?_, fun p => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hX
    exact ⟨singleton_subset_iff.2 (mem_filter.1 he).1, Nat.one_le_two_pow⟩
  · refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (a ^ 2))
    calc _ ≤ nodes * (a * (2 * (A * D))) * a := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ short
      _ = A * D * (nodes * (2 * a ^ 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega)).trans saving)
  · obtain ⟨S, replayable, few, covers⟩ := tests (rd p)
    refine ⟨S, fun lt => covers p lt (net.phase_lt p lt) rfl, replayable, Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (a ^ 2))⟩
    calc _ = #S * 2 ^ (3 * a ^ 2) * a := by ring
      _ ≤ A * (nodes * a) := (Nat.mul_le_mul_right _ few).trans_eq (by ring)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega)).trans saving)

end RamLinearTime.Certificate
