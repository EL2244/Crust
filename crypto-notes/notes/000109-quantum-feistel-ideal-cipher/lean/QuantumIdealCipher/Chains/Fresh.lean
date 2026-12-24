import QuantumIdealCipher.Chains.LeastMembers

/-! # The words that the simulator draws are fresh

The simulator answers a new query, and fills in the missing coordinates of a chain, with new uniform words. This is
faithful if the true words are independent of all that is known, including the entries in the cipher's table. Those
entries are ones whose words were known before, because an entry with one end beyond the chain and its neighbours is
useless. This is the linear algebra in Lemma 12.13. -/

noncomputable section
namespace QuantumIdealCipher
open Submodule LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K W : Submodule F2 V}
  {z : Point net.roundShape V} {Z : Cycle F}

/-- The coordinate `c` is independent of `W`, of the other coordinates, and of the cipher's table at a time when the
words in `W` and the coordinates in `done` are known. -/
def Cycle.Fresh (Z : Cycle F) (W : Submodule F2 V) (done : Set ℕ) (c : ℕ) : Prop :=
  ∃ f : V →ₗ[F2] F2, W ≤ ker f ∧ (∀ c', f (Z.x c') = if c' = c then 1 else 0) ∧
    ∀ e ∈ F.cipher.held (W ⊔ span F2 (Z.x '' done)), e.In (ker f)

/-- The arc has the cipher entry, or one end of the cycle is left for the cipher to choose: that end is beyond the
neighbours of the arc, and has no coordinate in `done`. -/
abbrev Arc.LeavesEnd (α : Arc net) (done : Set ℕ) : Prop :=
  α.Wraps ∨ (α.last + net.d < net.r ∧ ∀ c ∈ done, c < net.r) ∨ (net.d < α.first ∧ ∀ c ∈ done, net.d ≤ c)

namespace Database.Admissible
variable {A : Database net V} {f : V →ₗ[F2] F2} {c : ℕ} {j : Fin net.r}

/-! ## More about the chains of a presentation -/

/-- An entry on the chain or next to it has a known point. -/
theorem point_of_near (h : A.Admissible F) (hZ : Z.Touches A.space) (near : (A.chain Z).NearRound j) :
    ∃ back, ((Z.round j).point back).In A.space := by
  by_cases left : j + 1 = (A.chain Z).first.val
  · have after : Z.VertexIn A.space (j + 1) := ⟨hZ.mask, fun c _ _ => (h.isChain hZ).x c (by omega)⟩
    exact ⟨true, Cycle.VertexIn.point (back := true) after⟩
  · have before : Z.VertexIn A.space j := ⟨hZ.mask, fun c _ _ => (h.isChain hZ).x c (by omega)⟩
    exact ⟨false, Cycle.VertexIn.point (back := false) before⟩

/-- An entry with a known point involves no interior coordinate. -/
theorem in_ker_of_point (h : A.Admissible F) (hf : Z.Isolates A.space f c) (interior : (A.chain Z).Interior c)
    {w : net.Round V} (hw : w ∈ F.entries) {back : Bool} (point : (w.point back).In A.space) : w.In (ker f) := by
  obtain ⟨Z', hZ', j, rfl⟩ := mem_roundsOf_touching hw point
  obtain rfl | other := eq_or_ne Z' Z
  · have near := h.near_of_point hZ' point
    exact hf.round_in (by omega)
  · exact (hf.others Z' hZ' other).round j

/-- Every coordinate off the chain is independent of the known words and of the rest of the cycle. -/
theorem exists_marks (h : A.Admissible F) (hZ : Z.Touches A.space) (lt : c < net.r + net.d)
    (off : ¬ (A.chain Z).Has c) : ∃ f : V →ₗ[F2] F2, A.space ≤ ker f ∧ Z.Marks f c := by
  obtain interior | ⟨j, boundary⟩ := Arc.interior_or_boundary lt off
  · obtain ⟨f, isolates⟩ := h.exists_isolates hZ interior
    exact ⟨f, isolates.space, isolates.toMarks⟩
  · obtain ⟨f, detects⟩ := h.exists_detects (Z.round j)
    exact ⟨f, detects.space, detects.marks Z hZ _ _ rfl boundary⟩

/-- A chain that lies on a short arc is short. -/
theorem short_chain (h : A.Admissible F) (hZ : Z.Touches A.space) (tame : Z.WholeOrShort A.rounds)
    (incomplete : Z ∉ cycles F A.rounds) : (A.chain Z).Short (net.d + 3) := by
  have := net.bounds
  by_cases wraps : (A.chain Z).Wraps
  · exact .inr ⟨wraps, (h.isChain hZ).short wraps⟩
  obtain ⟨β, short, within⟩ := tame.resolve_left incomplete
  have onArc (j) (onChain : (A.chain Z).first.val ≤ j ∧ j < (A.chain Z).last.val) : β.HasRound j :=
    within ⟨j, by omega⟩ ((h.isChain hZ).round _ (.inl onChain))
  have hasFirst := onArc (A.chain Z).first
  have hasLast := onArc ((A.chain Z).last - 1)
  have endsBeyond := onArc β.last
  omega

/-! ## What the cipher's table holds -/

/-- The cipher's table does not hold an entry whose vertex at one end, of the given level, consists of interior
coordinates that `W` does not involve. -/
theorem cipher_notMem_held (h : A.Admissible F) (hZ : Z.Touches A.space) (le : W ≤ reach F A.space) {level : ℕ}
    (outer : level = 0 ∨ level = net.r) (interior : ∀ l < net.d, (A.chain Z).Interior (level + l))
    (unknown : ∀ l < net.d, ∀ f, Z.Isolates A.space f (level + l) → W ≤ ker f) : Z.cipher ∉ F.cipher.held W := by
  intro held
  obtain ⟨back, rfl⟩ : ∃ back, level = net.outer (!back) := outer.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  refine F.cipher.reduced_held W _ held (useless_cipher back fun l => ?_)
  obtain ⟨f, isolates⟩ := h.exists_isolates hZ (interior l l.2)
  refine ⟨f, unknown l l.2 f isolates, isolates.toMarks, fun e he other => ?_⟩
  obtain ⟨Z', hZ', rfl⟩ := h.closed_extend.held_subset_ciphers le he
  exact (isolates.others Z' hZ' fun same => other (same ▸ rfl)).cipher

/-- If `W` involves no interior coordinate of a cycle, the cipher's table holds its entry only if its words are known.
For a short chain that avoids the cipher is far from one of the two ends. -/
theorem cipher_in_of_held (h : A.Admissible F) (hZ : Z.Touches A.space) (tame : Z.WholeOrShort A.rounds)
    (le : W ≤ reach F A.space) (unknown : ∀ f c, Z.Isolates A.space f c → (A.chain Z).Interior c → W ≤ ker f)
    (held : Z.cipher ∈ F.cipher.held W) : Z.cipher.In A.space := by
  have := net.bounds
  by_cases complete : Z ∈ cycles F A.rounds
  · exact (Cycle.in_of_rounds fun j => h.rounds_in _ (complete j)).cipher
  have short := h.short_chain hZ tame complete
  refine h.ciphers_in _ ((h.isChain hZ).wraps (by_contra fun straight => ?_))
  obtain ⟨level, outer, interior⟩ :
      ∃ level, (level = 0 ∨ level = net.r) ∧ ∀ l < net.d, (A.chain Z).Interior (level + l) := by
    by_cases low : (A.chain Z).last + net.d < net.r
    exacts [⟨_, .inr rfl, by omega⟩, ⟨_, .inl rfl, by omega⟩]
  exact h.cipher_notMem_held hZ le outer interior (fun l lt f hf => unknown f _ hf (interior l lt)) held

/-- The coordinates off a chain are fresh, for as long as one end of the cycle is left to the cipher. -/
theorem fresh (h : A.Admissible F) (tame : ∀ Z : Cycle F, Z.WholeOrShort A.rounds) (known : W ≤ A.space)
    (hZ : Z.Touches A.space) (lt : c < net.r + net.d) (off : ¬ (A.chain Z).Has c) {done : Set ℕ}
    (leaves : (A.chain Z).LeavesEnd done) : Z.Fresh W done c := by
  obtain ⟨f, space, marks⟩ := h.exists_marks hZ lt off
  suffices old : ∀ e ∈ F.cipher.held (W ⊔ span F2 (Z.x '' done)), e.In A.space from
    ⟨f, known.trans space, marks.x, fun e he => (old e he).mono space⟩
  clear off
  have := net.bounds
  have below {U} (le : A.space ≤ U) (mem : ∀ c ∈ done, Z.x c ∈ U) : W ⊔ span F2 (Z.x '' done) ≤ U :=
    sup_le (known.trans le) (span_le.2 fun _ ⟨c, hc, same⟩ => same ▸ mem c hc)
  have inside := below le_reach fun c _ => hZ.in_reach.x c
  intro e held
  obtain ⟨Z', hZ', rfl⟩ := h.closed_extend.held_subset_ciphers inside held
  obtain other | rfl := ne_or_eq Z Z'
  · exact h.cipher_in_of_held hZ' (tame Z') inside
      (fun g _ isolates _ => below isolates.space fun c _ => (isolates.others Z hZ other).x c) held
  -- The entry of `Z` itself is held only if it was there before.
  refine h.ciphers_in _ ((h.isChain hZ).wraps (by_contra fun straight => ?_))
  obtain ⟨_, ciphertextLeft⟩ | ⟨_, plaintextLeft⟩ := leaves.resolve_left straight
  · refine h.cipher_notMem_held hZ inside (.inr rfl) (by omega) (fun l _ g isolates => ?_) held
    exact below isolates.space fun c hc => isolates.zero c (Nat.ne_of_lt (Nat.lt_add_right l (ciphertextLeft c hc)))
  · refine h.cipher_notMem_held hZ inside (.inl rfl) (by omega) (fun l _ g isolates => ?_) held
    exact below isolates.space fun c hc => isolates.zero c fun same => absurd (plaintextLeft c hc) (by omega)

end Database.Admissible

/-! ## The simulator's draws -/

/-- The answer at a round point that is not in the simulator's table is fresh. -/
theorem Generic.answer_fresh (hF : Generic F) (hK : K.FG) (hz : z.In K) (new : F.entryAt z ∉ ideal F K) :
    ∃ f : V →ₗ[F2] F2, K ⊔ spanOf (ideal F K) ≤ ker f ∧ f (F.answer z 0) = 1 ∧
      ∀ e ∈ F.cipher.held (F.learn (K ⊔ spanOf (ideal F K)) z), e.In (ker f) := by
  obtain ⟨U, le, closed⟩ := hF.exists_ideal hK
  have old : K ⊔ spanOf (ideal F K) ≤ U := sup_le le (spanOf_le.2 closed.rounds_in)
  have point : ((F.entryAt z).point z.back).In U := (F.entryAt_matches z).symm ▸ hz.mono le
  -- The entry is next to a chain, so its answer is a boundary variable.
  obtain ⟨Z, hZ, j, same⟩ := mem_roundsOf_touching (F.entryAt_mem z) point
  obtain ⟨f, detects⟩ := closed.exists_detects (Z.round j)
  have near := closed.near_of_point (back := z.back) hZ (same ▸ point)
  have one : f (F.answer z 0) = 1 := by
    obtain ⟨back, -, detected⟩ := closed.detects_answer hZ detects near (same ▸ new)
    refine (F2.eq_zero_or_one _).resolve_left fun zero => ?_
    have undetected : (Z.round j).In (ker f) :=
      same ▸ (hz.mono (le.trans detects.space)).entry fun l => Subsingleton.elim 0 l ▸ zero
    exact zero_ne_one ((mem_ker.1 (undetected _)).symm.trans detected)
  refine ⟨f, old.trans detects.space, one, fun e held => Entry.In.mono ?_ detects.space⟩
  -- It involves no interior variable, so the cipher's table gains nothing.
  have inside := Oracle.learn_le (old.trans le_reach) (in_reach_of_point (F.entryAt_mem z) point)
  obtain ⟨Z', hZ', rfl⟩ := closed.closed_extend.held_subset_ciphers inside held
  refine closed.cipher_in_of_held hZ' (closed.growsTo.wholeOrShort closed.saturated Z') inside ?_ held
  intro g c isolates interior
  exact Oracle.learn_le (old.trans isolates.space) (closed.in_ker_of_point isolates interior (F.entryAt_mem z) point)

/-- The round entries `R` and the cipher entries `H` meet the cycle in the short arc `α`, and the coordinates off the
arc may be drawn afresh. -/
structure Cycle.FreshBeyond (Z : Cycle F) (α : Arc net) (K : Submodule F2 V) (R : Set (net.Round V))
    (H : Set (net.Cipher V)) : Prop where
  short : α.Short (net.d + 3)
  rounds : ∀ j : Fin net.r, Z.round j ∈ R ↔ α.HasRound j
  cipher : Z.cipher ∈ H → α.Wraps
  fresh : ∀ c < net.r + net.d, ¬ α.Has c → ∀ done, α.LeavesEnd done → Z.Fresh (K ⊔ spanOf R ⊔ spanOf H) done c

/-- Let the simulator have added the entry at `z`, completed the cycles `𝒵`, and asked for the cipher entries `H`. Then
it can complete any further cycle that has a window with fresh words. -/
theorem Generic.chain_fresh (hF : Generic F) (hK : K.FG) (hz : z.In K) {𝒵 : Set (Cycle F)} {R : Set (net.Round V)}
    {H : Set (net.Cipher V)} (h𝒵 : 𝒵 ⊆ cycles F (ideal F (F.learn K z)))
    (hR : R = insert (F.entryAt z) (ideal F K) ∪ roundsOf 𝒵) (asked : Asked F (K ⊔ spanOf R) H)
    (window : Z.HasWindow R) (incomplete : Z ∉ cycles F R) : ∃ α, Z.FreshBeyond α K R H := by
  obtain ⟨U, le, closed⟩ := hF.exists_ideal hK
  -- What the simulator has is a stage of the closure procedure, and so an admissible presentation.
  have grows : (Database.mk U (ideal F K) (idealCiphers F K)).GrowsTo F R := by
    have first := closed.growsTo.insert (hz.mono le)
    rw [hF.ideal_learn hK hz] at h𝒵
    exact hR ▸ first.union fun Z hZ => first.generated.anchors (h𝒵 hZ)
  have old (Z) (window) : Z ∈ cycles F R := cycles_mono grows.base (closed.saturated Z window)
  have admissible := grows.admissible_add old (asked.mono (sup_le_sup_right le _))
  have tame := grows.wholeOrShort old
  have hZ := window.touches admissible.rounds_in
  have short := admissible.short_chain hZ (tame Z) incomplete
  exact ⟨_, {
    short
    rounds _ := admissible.round_mem_iff hZ
    cipher mem := ((admissible.isChain hZ).cipher (.inr mem)).resolve_right (by have := net.bounds; omega)
    fresh _ lt off _ leaves := admissible.fresh tame (sup_le_sup_right (sup_le_sup_right le _) _) hZ lt off leaves }⟩

end QuantumIdealCipher
