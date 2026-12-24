import EKEX.Program.Batch
import EKEX.Size.Messages
import EkexMemory.Size.Blocks

/-! # The rounds, with shorter frames

The rounds are written as in eKEX, except for Bob's frames, of which the variant has many more. A frame vector lies in the dual of the code
that Alice has just sent and vanishes on its pivots. So Bob need only send its entries at the other pivots of the dual. This saves 3 GB. -/

noncomputable section
namespace EkexMemory
open Complexity Matrix Finset EKEX EKEX.Run EKEX.Size
set_option synthInstance.maxSize 4000
variable (S : Schedule) (r : ℕ) {p V : ℕ} [Modulus p]

/-- The vectors in a reply come from a frame for the code `C`. -/
def Framed (C : Code p (S.Coord r)) (m : S.Reply r p) : Prop :=
  ∃ b ∈ (randomFrame C (S.added r)).support, (m.joined = fun j : Fin _ => S.temporary r b j) ∧ m.deleted = S.deletedEntry r b

/-- So do those of all replies before round `r`. -/
def FramedPast : ∀ r, S.Past p r → Prop
  | 0, _ => True
  | r + 1, m => FramedPast r m.1 ∧ Framed S r m.2.1.2.code m.2.2

theorem framedPast_rounds (D : ℕ → ℕ) (alice : Fin V → AliceScript p S.marked) (bob : Fin V → BobScript p S.marked) :
    ∀ s ∈ (S.rounds D alice bob r).support, ∀ i, FramedPast S r (s i).past := by
  induction r with
  | zero => exact fun _ _ _ => trivial
  | succ r ih =>
    intro s mem i
    obtain ⟨old, hold, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨before, exchanged, mem⟩ := Law.mem_support_bind.1 mem
    simp only [Schedule.exchange_eq] at exchanged
    obtain ⟨m, replied, prepared⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 exchanged i)
    obtain ⟨_, -, extended⟩ := Law.mem_support_map.1 prepared
    obtain ⟨b, frame, replied⟩ := Law.mem_support_bind.1 replied
    obtain ⟨g, -, rfl⟩ := Law.mem_support_map.1 replied
    rw [S.past_of_send _ mem, ← extended]
    exact ⟨ih old hold i, b, frame, rfl, rfl⟩

/-- The part of the vectors in a reply that depends on the frame. -/
def frameParts (m : S.Reply r p) : Fin (S.joined r) ⊕ S.Deleted r → S.Coord r → ZMod p :=
  Sum.elim (fun j i => m.joined j i - S.temporary r 0 j i) fun k i => m.deleted k i - S.deletedEntry r 0 k i

/-- The number of field elements in a reply, and the number of bits in the rounds before `r`. -/
def replySize : ℕ := S.replyCodeSize r +
  (S.length r + (-S.excess r).toNat * (S.joined r + (S.punctured r + S.pairs r)) + (S.punctured r + S.pairs r + S.length (r + 1)))

@[inherit_doc replySize] def pastSize (V : ℕ) (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => pastSize V D r + ((S.offersSize r V (D r) / 15 + 1) * 86 + (V * replySize S r / 15 + 1) * 86)

variable {S r}

/-- These parts lie in the dual code, and are zero at all but `-excess` of its pivots. -/
theorem Framed.short {C : Code p (S.Coord r)} {m : S.Reply r p} (framed : Framed S r C m) (dim : 2 * (C.dim : ℤ) = S.length r + S.excess r) :
    (∀ j, frameParts S r m j ∈ C.dual) ∧
      ∃ s : Finset (S.Coord r), #s ≤ (-S.excess r).toNat ∧ ∀ i ∉ s, ∀ j, frameParts S r m j i * echelon C.dual i i = 0 := by
  obtain ⟨b, mem, joined, deleted⟩ := framed
  have spanned (D : Code p (S.Coord r)) (inside : ∀ a, b a ∈ D) : ∀ j, frameParts S r m j ∈ D := by
    have one k : S.temporary r b k - S.temporary r 0 k ∈ D := by unfold Schedule.temporary; split_ifs <;> simp [inside]
    rintro (j | k)
    · change m.joined j - S.temporary r 0 j ∈ D
      rw [joined]; exact one j
    · change m.deleted k - S.deletedEntry r 0 k ∈ D
      simp only [deleted, Schedule.deletedEntry]; split_ifs
      · exact one _
      · rw [add_sub_add_comm, ← smul_sub]; exact D.add_mem (one _) (D.smul_mem _ (one _))
  by_cases possible : ∃ b : Fin (S.added r) → _, IsFrame C b
  · have frame := (mem_support_uniformOn possible).1 mem
    have pivots : univ.filter (fun j => echelon C j j ≠ 0) ⊆ univ.filter fun j => echelon C.dual j j ≠ 0 := fun j pivot =>
      mem_filter.2 ⟨mem_univ j, echelon_pivot_iff.2 ((echelon_pivot_iff.1 (mem_filter.1 pivot).2).imp fun _ h => ⟨frame.selfOrthogonal h.1, h.2⟩)⟩
    have count := card_sdiff_add_card_eq_card pivots
    refine ⟨spanned _ frame.mem_dual, univ.filter (fun j => echelon C.dual j j ≠ 0) \ univ.filter fun j => echelon C j j ≠ 0, ?_, fun i outside j => ?_⟩
    · have total := C.dim_add_dim_dual
      rw [card_pivots, card_pivots] at count
      simp only [Schedule.length, Fintype.card_sum, Fintype.card_fin] at total dim
      omega
    · by_cases pivot : echelon C.dual i i = 0
      · rw [pivot, mul_zero]
      · exact mul_eq_zero_of_left (spanned (LinearMap.ker (LinearMap.proj i)) (fun a => frame_reduced mem a i (by simpa [pivot] using outside)) j) _
  · rw [randomFrame, uniformOn, ite_eq_right possible, Law.support_pure, mem_singleton] at mem
    have zero j : frameParts S r m j = 0 := spanned ⊥ (fun a => mem ▸ rfl) j
    exact ⟨fun j => zero j ▸ zero_mem _, ∅, Nat.zero_le _, fun i _ j => by simp [zero]⟩

/-- **One round.** -/
theorem streams_round (valid : S.Valid) (lt : r < S.last) (middle : (S.middle r).Sized 0) (few : V ≤ 400) (D : ℕ)
    (short : S.offersSize r V D < 2 ^ 39 ∧ V * replySize S r < 2 ^ 39) :
    Streams (fun i : Idx (Fin V → S.Offer r 53 × S.Reply r 53) => Sum.elim (fun _ => 2 * r) (fun _ => 2 * r + 1) i.2)
      (fun m => (∀ k, OnPolynomial D fun i => (m i).1.1 k) ∧
        ∀ i, S.HasBody r (m i).1.1 (m i).1.2.code ∧ S.TypicalReply r (m i).2 ∧ Framed S r (m i).1.2.code (m i).2)
      ((S.offersSize r V D / 15 + 1) * 86 + (V * replySize S r / 15 + 1) * 86) (2 ^ 79) := by
  have sized := valid.2.1 r lt.le
  obtain ⟨size, _, _, _⟩ := sized.bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have rows : (-S.excess r).toNat ≤ 11000 := by unfold Schedule.Sized Schedule.hullDim at sized; omega
  have replies := (((valid.packs_replyCode (p := 53) lt middle).prod ((packs_rows (J := Fin (S.joined r) ⊕ S.Deleted r) (size.trans (by omega)) rows
    (by simp; omega)).prod (Packs.vector (S.Deleted r ⊕ S.Coord (r + 1))))).pi (Fin V)).mono (m := V * replySize S r) (t := 2 ^ 77)
    (by simp [replySize, Schedule.length]) (by rw [Fintype.card_fin]; omega)
  have cut : HasCirc (fun (m : (Fin V → S.Offer r 53) × (Fin V → S.Reply r 53)) k => ((m.2 k).commitment.code,
      fun i j => frameParts S r (m.2 k) j i * echelon (m.1 k).2.code.dual i i, (m.2 k).commitment.syndrome)) (2 ^ 76) := by circuit [frameParts]
  have restore : HasCirc (fun (m : (Fin V → S.Offer r 53) × (Fin V → Code 53 _ × (S.Coord r → Fin (S.joined r) ⊕ S.Deleted r → ZMod 53) × _)) k =>
      (⟨fun j i => ∑ l, (m.2 k).2.1 l (.inl j) * echelon (m.1 k).2.code.dual l i + S.temporary r 0 j i,
        fun j i => ∑ l, (m.2 k).2.1 l (.inr j) * echelon (m.1 k).2.code.dual l i + S.deletedEntry r 0 j i, (m.2 k).1, (m.2 k).2.2⟩ : S.Reply r 53))
      (2 ^ 76) := by circuit
  refine (streams_by_run (streams_given (((sized.packs_offers few D).streams blocks_53 short.1 (2 * r)).prod
    (replies.streams blocks_53 short.2 (2 * r + 1))) (fun _ => Nat.le_succ _) cut restore)).mono (fun m ⟨polynomial, typical⟩ => ?_) le_rfl (by norm_num)
  have frames k := (typical k).2.2.short (sized.dim_eq ⟨_, (typical k).1⟩)
  refine ⟨⟨⟨polynomial, fun k => (typical k).1⟩, fun k => ⟨(typical k).2.1.1, (frames k).2, trivial⟩⟩, funext fun k => ?_⟩
  have back j i : ∑ l, frameParts S r (m k).2 j l * echelon (m k).1.2.code.dual l l * echelon (m k).1.2.code.dual l i = frameParts S r (m k).2 j i :=
    (sum_congr rfl fun l _ => by rcases isEchelon_echelon (m k).1.2.code.dual l with zero | ⟨one, -⟩; exacts [by simp [zero], by simp [one]]).trans
      (congrFun (mem_iff_vecMul_echelon.1 ((frames k).1 j)) i)
  simp only [back]
  simp [frameParts]

/-- **All rounds before `r`.** -/
theorem streams_past (valid : S.Valid) (middles : ∀ r < S.last, (S.middle r).Sized 0) (few : V ≤ 400) (D : ℕ → ℕ)
    (short : ∀ r < S.last, S.offersSize r V (D r) < 2 ^ 39 ∧ V * replySize S r < 2 ^ 39) (le : r ≤ S.last) :
    Streams (fun i : Idx (Fin V → S.Past 53 r) => S.turn 53 r i.2) (fun m => S.Interpolated D r m ∧ ∀ i, S.TypicalPast r (m i) ∧ FramedPast S r (m i))
      (pastSize S V D r) (r * 2 ^ 79) := by
  induction r with
  | zero => exact (streams_plain _).mono (fun _ _ => trivial) (Complexity.len_fun.trans_le (Nat.mul_le_mul_left _ Complexity.len_unit.le)) (Nat.zero_le _)
  | succ r ih =>
    exact (streams_by_run ((ih (by omega)).prod (streams_round valid le (middles r le) few (D r) (short r le)))).mono
      (fun m h => ⟨⟨h.1.1, fun i => ⟨(h.2 i).1.1, (h.2 i).2.1⟩⟩, h.1.2, fun i => ⟨(h.2 i).1.2.1, (h.2 i).1.2.2, (h.2 i).2.2⟩⟩) le_rfl (by omega)

end EkexMemory
