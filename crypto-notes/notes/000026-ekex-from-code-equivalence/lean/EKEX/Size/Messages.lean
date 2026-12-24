import EKEX.Size.Streams
import EKEX.Size.Typical
import EKEX.Run.RoundCircuits

/-! # The messages of the rounds

Alice sends her polynomials, and for each run a header and a syndrome. Bob sends, for each run, the header and body of his code
after the reductions, its entries at the merged pairs, his frame and a syndrome. -/

noncomputable section
namespace EKEX.Schedule
open Complexity Matrix Run Size
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p] {V : ℕ}

/-! ## The numbers of field elements -/

def codeDim : ℕ := ((S.length r + S.excess r) / 2).toNat

def headerSize : ℕ := S.headerLength r + 24 * (S.headerLength r - 24)

def offersSize (V D : ℕ) : ℕ := S.bodyLength r * (2 * D) + V * (S.headerSize r + S.length r)

def replyCodeSize : ℕ :=
  (S.middle r).headerSize 0 + 2 * (S.middle r).bodyLength 0 + ((S.middle r).length 0 + (S.middle r).codeDim 0 * S.pairs r)

def frameRows : ℕ := if S.added r = 0 then 0 else S.length r - S.codeDim r

def replySize : ℕ :=
  S.replyCodeSize r + (S.length r + S.frameRows r * (S.joined r + (S.punctured r + S.pairs r)) + (S.punctured r + S.pairs r + S.length (r + 1)))

/-- The number of bits in the rounds before `r`. -/
def pastSize (V : ℕ) (D : ℕ → ℕ) (digits width : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => pastSize V D digits width r + ((S.offersSize r V (D r) / digits + 1) * width + (V * S.replySize r / digits + 1) * width)

variable {S r}

theorem packs_polynomial (few : V ≤ 400) (D : ℕ) : Packs p (OnPolynomial (p := p) (V := V) D) (2 * D) (2 ^ 40) := by
  have dim : (polynomials p V D).dim ≤ 2 * D := dim_polynomials_le
  obtain ⟨G, spans, free⟩ := (polynomials p V D).exists_generator rfl
  obtain ⟨L, inverse⟩ := G.vecMulLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 free)
  have : (polynomials p V D).dim ≤ 800 := (LinearCode.dim_le_card _).trans (by simp; omega)
  refine ((Packs.vector _).via (2 ^ 40) (fun f => L (ofPairs f)) (fun y => toPairs (y ᵥ* G)) (by circuit [ofPairs.eq_unfold])
    (by circuit [toPairs.eq_unfold]) fun f h => ⟨trivial, ?_⟩).mono (by simpa using dim) (by simp)
  obtain ⟨y, e⟩ := LinearCode.mem_ofGenerator.1 (spans.ge (show ofPairs f ∈ polynomials p V D from mem_polynomials.2 h))
  show toPairs (L (ofPairs f) ᵥ* G) = f
  rw [← e, show L (y ᵥ* G) = y from LinearMap.congr_fun inverse y, e]; rfl

theorem Sized.header_of (sized : S.Sized r) {β} {C : Code p (S.Coord r)} (h : S.HasBody r β C) :
    (reduce (sized.hull C)).dim = 24 ∧ S.decode r (reduce (sized.hull C)) β = C := by
  obtain ⟨Z, hZ, rfl⟩ := h
  rw [sized.hull_decode, reduce_lift]
  exact ⟨hZ.2, rfl⟩

theorem Sized.packs_header (sized : S.Sized r) : Packs p (fun Z : Code p (Fin (S.headerLength r)) => Z.dim = 24) (S.headerSize r) (2 ^ 63) := by
  simpa only [Fintype.card_fin, headerSize] using
    packs_code (p := p) (I := Fin (S.headerLength r)) (k := 24) (by have := sized.chart_bounds.1; simp; omega) (by omega)

theorem Sized.packs_offers (sized : S.Sized r) (few : V ≤ 400) (D : ℕ) :
    Packs p (fun m : Fin V → S.Offer r p => (∀ k, OnPolynomial D fun i => (m i).1 k) ∧ ∀ i, S.HasBody r (m i).1 (m i).2.code)
      (S.offersSize r V D) (2 ^ 74) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  obtain ⟨_, _, _⟩ := sized.chart_bounds
  refine ((((packs_polynomial few D).pi (Fin (S.bodyLength r))).prod
    ((sized.packs_header.prod (Packs.vector (S.Coord r))).pi (Fin V))).via (3 * 2 ^ 72)
    (fun m => (fun k i => (m i).1 k, fun i => (reduce (sized.hull (m i).2.code), (m i).2.syndrome)))
    (fun y i => (fun k => y.1 k i, ⟨S.decode r (y.2 i).1 fun k => y.1 k i, (y.2 i).2⟩)) (by circuit [reduce_eq, Sized.hull]) (by circuit)
    fun m h => ⟨⟨h.1, fun i => ⟨(sized.header_of (h.2 i)).1, trivial⟩⟩, ?_⟩).mono
    (by simp [offersSize, length]) (by simp only [Fintype.card_fin]; omega)
  exact funext fun i => Prod.ext rfl (Commitment.ext (sized.header_of (h.2 i)).2 rfl)

theorem Sized.packs_charted (sized : S.Sized r) : Packs p (S.Charted (p := p) r) (S.headerSize r + 2 * S.bodyLength r) (2 ^ 63 + 0 + 2 ^ 67) := by
  obtain ⟨_, _, _, _⟩ := sized.bounds
  obtain ⟨_, _, _⟩ := sized.chart_bounds
  refine (sized.packs_header.prod (Packs.pairs _)).via _ (fun C => (reduce (sized.hull C), sized.body C 0)) (fun y => S.decode r y.1 y.2)
    (by circuit [reduce_eq, Sized.hull]) (by circuit) fun C h => ?_
  have mem : sized.body C 0 ∈ (S.bodyOf r C).support := sized.bodyOf_eq C ▸ mem_support_law.2 ⟨0, rfl⟩
  have := sized.header_of ((mem_support_uniformOn h).1 mem)
  exact ⟨⟨this.1, trivial⟩, this.2⟩

variable (valid : S.Valid) (lt : r < S.last) (middle : (S.middle r).Sized 0)

include valid lt middle in
theorem Valid.packs_replyCode :
    Packs p (fun M => ∃ Y, S.TypicalWide (p := p) r Y ∧ M = push (S.merge r) Y) (S.replyCodeSize r) (3 * 2 ^ 66) := by
  obtain ⟨_, _, _, _⟩ := (valid.2.1 (r + 1) lt).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have card := Fintype.card_congr (S.toMiddle r)
  have few : (S.middle r).codeDim 0 ≤ 11000 := by unfold Sized hullDim codeDim at *; omega
  let mid : Fin (S.punctured r) ⊕ S.Coord (r + 1) → S.Deleted r ⊕ S.Coord (r + 1) := Sum.map (Fin.castAdd _) id
  have pack : HasCirc (fun M : Code p _ => ((M.restrict mid).restrict (S.toMiddle r), fun i k =>
      echelon (M.restrict (Sum.elim mid fun k => .inl (Fin.natAdd _ k))) (.inl i) (.inr k))) (2 ^ 62) := by circuit
  have project : HasCirc (fun y : Code p _ × (Fin (S.punctured r) ⊕ S.Coord (r + 1) → Fin (S.pairs r) → ZMod p) =>
      (y.1, fun i => echelon (y.1.restrict (S.toMiddle r).symm) i ᵥ* of y.2)) (2 ^ 62) := by circuit
  refine ((middle.packs_charted.prod (packs_rows (J := Fin (S.pairs r)) (card.symm.trans_le (middle.bounds.1.trans (by omega))) few
    (by simp; omega))).via _ _ (fun y => push (S.merge r) (lift (y.1.restrict (S.toMiddle r).symm) (-(of y.2)ᵀ, 0)))
    (Circuit.after project _ pack) (by circuit) ?_).mono (by rw [← card]; simp [replyCodeSize, length]) (by norm_num)
  rintro _ ⟨_, ⟨Z, t, charted, rfl⟩, rfl⟩
  -- The code is the graph of a linear map on `Z`.
  have graph (t : Shear p _ _) (c) : c ∈ push (S.merge r) (lift Z t) ↔
      c ∘ mid ∈ Z ∧ (fun k => c (.inl (Fin.natAdd _ k))) = -(t.1 *ᵥ (c ∘ mid)) := by
    rw [mem_push_merge, show Sum.elim (fun k => c (.inl (Fin.castAdd _ k))) (c ∘ Sum.inr) = c ∘ mid by ext (_ | _) <;> rfl]
    exact vec_mem_lift
  have above {u} (hu : u ∈ Z) : ∃ c ∈ push (S.merge r) (lift Z t), c ∘ mid = u := by
    have : Sum.elim (Fin.append (u ∘ Sum.inl) (-(t.1 *ᵥ u))) (u ∘ Sum.inr) ∘ mid = u := by ext (_ | _) <;> simp [mid]
    exact ⟨_, (graph t _).2 (by rw [this]; exact ⟨hu, funext (Fin.append_right _ _)⟩), this⟩
  have base : (push (S.merge r) (lift Z t)).restrict mid = Z :=
    le_antisymm (by rintro _ ⟨c, hc, rfl⟩; exact ((graph t c).1 hc).1) fun u hu => above hu
  have values {u} (hu : u ∈ Z) := echelon_extends (α := u) (y := -(t.1 *ᵥ u))
    (L := (push (S.merge r) (lift Z t)).restrict (Sum.elim mid fun k => .inl (Fin.natAdd _ k)))
    (by obtain ⟨c, hc, rfl⟩ := above hu; exact ⟨c, hc, funext (Sum.rec (fun _ => rfl) (congrFun ((graph t c).1 hc).2))⟩)
    fun a k ⟨c, hc, e⟩ leads => absurd ((congrFun e (.inr k)).symm.trans ((congrFun ((graph t c).1 hc).2 k).trans
      (by simp [show c ∘ mid = 0 from funext fun i => congrFun e (.inl i)]))) leads.1
  simp only [base, restrict_symm, values (echelon_row_mem Z _)]
  refine ⟨⟨charted, _, (card_pivots Z).trans_le ?_, fun i hi k => ?_⟩, Submodule.ext fun c => ?_⟩
  · have := middle.dim_eq charted
    have same : (Z.restrict (S.toMiddle r)).dim = Z.dim := (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (S.toMiddle r)).finrank_map_eq Z
    unfold codeDim; omega
  · simp [(isEchelon_echelon Z).row_eq_zero (i := i) (by simpa using hi)]
  · rw [graph, graph]
    refine and_congr_right fun hu => ?_
    rw [show -(of fun i => -(t.1 *ᵥ echelon Z i))ᵀ = t.1 * (echelon Z)ᵀ from Matrix.ext fun _ _ => neg_neg _, ← mulVec_mulVec,
      mulVec_transpose, mem_iff_vecMul_echelon.1 hu]

include valid lt middle in
theorem Valid.packs_reply : Packs p (S.TypicalReply (p := p) r) (S.replySize r) (2 ^ 68) := by
  have sized := valid.2.1 r lt.le
  obtain ⟨size, _, _, _⟩ := sized.bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have few : S.frameRows r ≤ 11000 := by have := sized.2.2; unfold frameRows; split_ifs <;> omega
  refine (((valid.packs_replyCode lt middle).prod ((packs_rows (J := Fin (S.joined r) ⊕ S.Deleted r) (size.trans (by omega)) few
    (by simp; omega)).prod (Packs.vector (S.Deleted r ⊕ S.Coord (r + 1))))).via (2 ^ 60)
    (fun m : S.Reply r p => (m.commitment.code,
      fun i => Sum.elim (fun j => m.joined j i - S.temporary r 0 j i) fun k => m.deleted k i - S.deletedEntry r 0 k i, m.commitment.syndrome))
    (fun y => ⟨fun j i => y.2.1 i (.inl j) + S.temporary r 0 j i, fun k i => y.2.1 i (.inr k) + S.deletedEntry r 0 k i, y.1, y.2.2⟩)
    (by circuit) (by circuit) fun m ⟨code, C, b, charted, frame, joined, deleted⟩ => ⟨⟨code, ?_, trivial⟩, by simp⟩).mono
    (by simp [replySize, length]) (by norm_num)
  obtain ⟨s, small, zero⟩ : ∃ s : Finset (S.Coord r), s.card ≤ S.frameRows r ∧ ∀ i ∉ s, ∀ a, b a i = 0 := by
    unfold frameRows
    split_ifs with none
    · exact ⟨∅, le_rfl, fun _ _ a => by have := a.2; omega⟩
    refine ⟨_, (card_nonpivots C).trans_le ?_, fun i hi a => frame_reduced frame a i (by simpa using hi)⟩
    have := sized.dim_eq charted
    simp only [codeDim, length, Fintype.card_sum, Fintype.card_fin] at this ⊢; omega
  refine ⟨s, small, fun i hi => ?_⟩
  have this (k) : S.temporary r b k i = S.temporary r 0 k i := by unfold temporary; split_ifs <;> simp [zero i hi]
  rintro (j | k)
  · simp [joined, this]
  · simp only [deleted, deletedEntry, Sum.elim_inr]; split_ifs <;> simp [this]

include valid in
/-- **The rounds of a half-batch,** message by message. -/
theorem Valid.streams_past (middles : ∀ r < S.last, (S.middle r).Sized 0) (few : V ≤ 400) (D : ℕ → ℕ) {digits width : ℕ}
    (blocks : Blocks p digits width) (short : ∀ r < S.last, S.offersSize r V (D r) < 2 ^ 39 ∧ V * S.replySize r < 2 ^ 39) (le : r ≤ S.last) :
    Streams (fun i : Idx (Fin V → S.Past p r) => S.turn p r i.2) (fun m : Fin V → S.Past p r => S.Interpolated D r m ∧ ∀ i, S.TypicalPast r (m i))
      (S.pastSize V D digits width r) (r * 2 ^ 78) := by
  induction r with
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, fun _ _ => false, fun _ _ => false, by simp, Circuit.const _, fun _ _ _ _ => rfl,
      Circuit.const _, fun _ _ _ _ => rfl, fun _ _ => funext fun i => Empty.elim i.2⟩
  | succ r ih =>
    have offers := ((valid.2.1 r (by omega)).packs_offers few (D r)).streams blocks (short r le).1 (2 * r)
    have replies := (valid.packs_reply (p := p) le (middles r le)).pi (Fin V)
    rw [Fintype.card_fin] at replies
    exact ((ih (by omega)).zip (Streams.zip (turn := fun _ => 2 * r) (turn' := fun _ => 2 * r + 1) offers
      (replies.streams blocks (short r le).2 _))).mono
      (fun m h => ⟨⟨h.1.1, fun i => (h.2 i).1⟩, ⟨h.1.2, fun i => (h.2 i).2.1⟩, fun i => (h.2 i).2.2⟩) le_rfl (by omega)

end EKEX.Schedule
