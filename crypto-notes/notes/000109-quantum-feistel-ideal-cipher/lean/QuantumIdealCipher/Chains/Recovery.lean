import QuantumIdealCipher.Chains.Detaching

/-! # The simulator recovers its old table

To be reversible, the simulator has to compute its old table from the new one. It cuts every complete cycle back,
removes the entries that are then useless, and completes the long chains again. This file shows that the result is the
old table (Lemmas 11.11 and 12.17).

The tests never remove an entry of the normal form from which the old table is generated, because each removal is a
legitimate reduction. And they remove every new entry, because the extension can be undone.

The paper cuts a cycle back to a minimal arc that passes its tests. We keep what lies on all such arcs, which needs no
choice. -/

noncomputable section
namespace QuantumIdealCipher
open Classical LinearMap Database
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K : Submodule F2 V}
  {A I : Database net V} {R : Set (net.Round V)} {keeps : Cycle F → ℕ → Prop} {Z Z' : Cycle F} {w : net.Round V}
  {cell : net.Round V → net.Round V}

/-! ## The first pass -/

/-- A round that is not kept lies off a short supporting arc. -/
theorem Generic.supports_of_cut (hF : Generic F) (hK : K.FG) (finite : R.Finite) (complete : Z ∈ cycles F R) {j : ℕ}
    (cut : ¬ keepsOf F K R Z j) :
    ∃ α : Arc net, α.Short (net.d + 3) ∧ (withHeld F K R).Supports Z α ∧ ¬ α.HasRound j := by
  have := net.bounds
  have sound {c} := hF.free_of_testsFree (c := c) hK finite complete
  by_contra none
  refine cut fun α short found => by_contra fun off => none ⟨α, short, fun c lt off => ?_, off⟩
  clear short
  obtain passes | ⟨high, passes⟩ | ⟨low, passes⟩ := found c lt off
  · exact (sound lt passes).1
  · exact (sound (by omega) passes).2 c lt (.inl ⟨ite_eq_left (by omega), high⟩)
  · exact (sound (by omega) passes).2 c lt (.inr ⟨(ite_eq_right (by omega)).trans (ite_eq_left (by omega)), low⟩)

/-- So an entry that is cut from one complete cycle lies on no other. -/
theorem Generic.cut_private (hF : Generic F) (hK : K.FG) (finite : R.Finite) (hZ : Z ∈ cycles F R)
    (hZ' : Z' ∈ cycles F R) {j : Fin net.r} (cut : ¬ keepsOf F K R Z j) (same : Z'.round j = Z.round j) : Z' = Z := by
  obtain ⟨α, short, supports, off⟩ := hF.supports_of_cut hK finite hZ cut
  exact supports.eq_of_round (fun _ => short) off (complete_withHeld hZ') same

/-- An arc with the round entries next to it, and also the cipher entry if they reach it. The simulator cannot tell
whether that entry is old. -/
theorem Arc.exists_prolonged_to_cipher (α : Arc net) : ∃ β : Arc net,
    (α.first.val ≤ 1 ∧ β.first.val = net.r ∨ 1 < α.first.val ∧ β.first.val + 1 = α.first) ∧
      (net.r ≤ α.last + 1 ∧ β.last.val = 0 ∨ α.last + 1 < net.r ∧ β.last.val = α.last + 1) :=
  ⟨⟨⟨if α.first.val ≤ 1 then net.r else α.first - 1, by grind⟩,
    ⟨if net.r ≤ α.last + 1 then 0 else α.last.val + 1, by grind⟩⟩, by grind, by grind⟩

/-- Of a new cycle, nothing is kept beyond the old chain and its two neighbours. -/
theorem Database.GrowsTo.near_of_keeps (g : A.GrowsTo F R) (le : K ≤ A.space) (hZ : Z.Touches A.space)
    (short : (A.chain Z).Short (net.d + 1)) {j : Fin net.r} (kept : keepsOf F K R Z j) : (A.chain Z).NearRound j := by
  have := net.bounds
  have passes := g.testsFree le hZ
  generalize A.chain Z = α at short passes ⊢
  obtain ⟨β, first, last⟩ := α.exists_prolonged_to_cipher
  suffices β.HasRound j by omega
  refine kept β (by omega) fun c lt off => ?_
  -- A coordinate at an end is found by its own test, unless the chain comes too near the other end.
  by_cases plaintext : c < net.d ∧ net.r ≤ α.last + net.d
  · exact .inr (.inr ⟨plaintext.1, passes _ (by omega) (by omega) (by omega)⟩)
  by_cases ciphertext : net.r ≤ c ∧ α.first ≤ net.d
  · exact .inr (.inl ⟨ciphertext.1, passes _ (by omega) (by omega) (by omega)⟩)
  · exact .inl (passes _ (by omega) (by omega) (by omega))

/-- A database with no useless entry is part of any larger table, with what the cipher holds beside it. -/
theorem Database.NoUseless.sub_withHeld (h : (A.withSpace K).NoUseless) (presents : A.Presents F) (sub : A.rounds ⊆ R) :
    (A.withSpace K).Sub (withHeld F K R) :=
  ⟨le_rfl, sub, Oracle.subset_held presents.ciphers_mem (presents.finiteIn K).ciphers
    (h.ciphers.mono (sup_le_sup_left (spanOf_mono sub) _))⟩

/-- The first pass keeps the old chain of each new cycle, and at most its two neighbours besides. -/
theorem Generic.cutsBack (hF : Generic F) (hK : K.FG) (closed : A.Closed F) (le : K ≤ A.space)
    (noUseless : (A.withSpace K).NoUseless) (g : A.GrowsTo F R) : A.CutsBack R (keepsOf F K R) where
  toGrowsTo := g
  near Z complete new j kept := by
    have hZ := (g.anchors complete).touches
    exact g.near_of_keeps le hZ ((closed.complete_or_short hZ).resolve_left fun old => new old.rounds) kept
  old Z complete new j old := by
    by_contra cut
    obtain ⟨α, short, supports, off⟩ := hF.supports_of_cut hK g.finite complete cut
    obtain ⟨β, hβ, within⟩ := (closed.tame Z).resolve_left fun old => new old.rounds
    replace supports := supports.mono (noUseless.sub_withHeld closed.toPresents g.base)
    exact off ((noUseless.within supports short hβ ⟨within.round, within.cipher⟩).round j old)

/-- It keeps every entry of the normal form. -/
theorem Generic.kept_of_normalForm (hF : Generic F) (hK : K.FG) (normal : I.NormalForm F K) (finite : R.Finite)
    (sub : I.rounds ⊆ R) (hw : w ∈ I.rounds) : Kept R (keepsOf F K R) w := by
  refine ⟨sub hw, fun Z complete j same => by_contra fun cut => ?_⟩
  obtain ⟨α, short, supports, off⟩ := hF.supports_of_cut hK finite complete cut
  replace supports := supports.mono (normal.stripped.sub_withHeld normal.toPresents sub)
  exact off ((normal.stripped.cut Z α short supports).round j (same ▸ hw))

/-! ## The second pass -/

namespace Database.CutsBack

/-- While all complete cycles are detached, the cells hold the kept entries and the coordinates that are not erased. -/
theorem detached_le (h : A.CutsBack R keeps) (detached : AllDetached R keeps cell) {U : Submodule F2 V}
    (space : A.space ≤ U) (kept : ∀ w, Kept R keeps w → w.In U)
    (x : ∀ Z ∈ cycles F R, ∀ c, ¬ net.Erases (net.detachKept (keeps Z)) c → Z.x c ∈ U) : spanOf (cell '' R) ≤ U := by
  refine spanOf_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain stays | ⟨Z, complete, j, rfl, cut⟩ := kept_or_cut keeps hw
  · rw [detached.kept w stays]
    exact kept w stays
  · rw [detached.cut Z complete j cut]
    exact Cycle.detach_round_in (space (h.anchors complete).touches.mask) (x Z complete) j

theorem detached_le_reach (h : A.CutsBack R keeps) (detached : AllDetached R keeps cell) (le : K ≤ A.space) :
    K ⊔ spanOf (cell '' R) ≤ reach F A.space :=
  sup_le (le.trans le_reach) <| h.detached_le detached le_reach
    (fun w kept => h.admissible.admissible_extend.rounds_in w (h.subset_extend kept.1))
    (fun _ complete c _ => (h.anchors complete).touches.in_reach.x c)

/-- They involve an interior coordinate only if its cycle is complete and it is not erased. -/
theorem detached_le_ker (h : A.CutsBack R keeps) (detached : AllDetached R keeps cell) (le : K ≤ A.space)
    {g : V →ₗ[F2] F2} {c : ℕ} (isolates : Z.Isolates A.space g c) (interior : (A.chain Z).Interior c)
    (erased : Z ∈ cycles F R → net.Erases (net.detachKept (keeps Z)) c) : K ⊔ spanOf (cell '' R) ≤ ker g := by
  refine sup_le (le.trans isolates.space) (h.detached_le detached isolates.space (fun w kept => ?_) ?_)
  · obtain ⟨back, point⟩ := h.point_of_kept kept
    exact h.admissible.in_ker_of_point isolates interior (h.mem kept.1) point
  · intro Z' complete c' stays
    obtain rfl | other := eq_or_ne Z' Z
    · exact isolates.zero c' fun same => stays (same ▸ erased complete)
    · exact (isolates.others Z' (h.anchors complete).touches other).x c'

/-- If a new kept entry determines a coordinate at one end of a cycle, then all the kept rounds are near that end. So
the other end has been erased, and the cipher entry dropped. -/
theorem leaf_in_middle (h : A.CutsBack R keeps) (closed : A.Closed F) (detached : AllDetached R keeps cell)
    (le : K ≤ A.space) (complete : Z ∈ cycles F R) {j : Fin net.r} (kept : keeps Z j) (new : Z.round j ∉ A.rounds)
    (held : Z.cipher ∈ F.cipher.held (K ⊔ spanOf (cell '' R))) :
    net.d ≤ net.leafCoordinate (keeps Z) j ∧ net.leafCoordinate (keeps Z) j < net.r := by
  have := net.bounds
  have hZ := (h.anchors complete).touches
  have short := (closed.complete_or_short hZ).resolve_left fun old => new (old.rounds _)
  have boundary := h.boundary complete kept new
  have near (i) (lt : i < net.r) : keeps Z i → (A.chain Z).NearRound i := h.near_of_keeps (j := ⟨i, lt⟩) complete
  have inside := h.detached_le_reach detached le
  refine ⟨not_lt.1 fun low => ?_, not_le.1 fun high => ?_⟩
  · obtain ⟨_, _⟩ : ¬ (A.chain Z).Wraps ∧ (A.chain Z).last + net.d < net.r := by omega
    clear short boundary
    have forwards : net.detachKept (keeps Z) = some false := ite_eq_left fun i lt kept => by have := near i lt kept; omega
    refine closed.cipher_notMem_held hZ inside (.inr rfl) (by omega) (fun l _ g isolates => ?_) held
    exact h.detached_le_ker detached le isolates (by omega) fun _ => .inl ⟨forwards, by omega⟩
  · obtain ⟨_, _, _⟩ : ¬ (A.chain Z).Wraps ∧ net.d < (A.chain Z).first ∧ net.r ≤ j + net.d := by omega
    clear short boundary
    have backwards : net.detachKept (keeps Z) = some true := by
      rw [Network.detachKept, ite_eq_right fun all => absurd (all _ j.2 kept) (by omega)]
      exact ite_eq_left fun i lt kept => by have := near i lt kept; omega
    refine closed.cipher_notMem_held hZ inside (.inl rfl) (by omega) (fun l _ g isolates => ?_) held
    exact h.detached_le_ker detached le isolates (by omega) fun _ => .inr ⟨backwards, by omega⟩

/-- So the variable of a new kept entry does not occur in the cipher's table. -/
theorem held_in_ker (h : A.CutsBack R keeps) (closed : A.Closed F) (detached : AllDetached R keeps cell)
    (le : K ≤ A.space) (kept : Kept R keeps w) (new : w ∉ A.rounds) {f : V →ₗ[F2] F2} (detects : A.Detects F f w) :
    ∀ e ∈ F.cipher.held (K ⊔ spanOf (cell '' R)), e.In (ker f) := by
  intro e held
  have inside := h.detached_le_reach detached le
  obtain ⟨Z, hZ, rfl⟩ := closed.closed_extend.held_subset_ciphers inside held
  by_cases complete : Z ∈ cycles F R
  · by_cases through : Z.round w.tag.1 = w
    · obtain ⟨low, high⟩ :=
        h.leaf_in_middle closed detached le complete (kept.2 Z complete _ through) (by rwa [through]) held
      exact (h.marks kept new detects complete through).cipher_in low high
    · exact (detects.in_ker hZ through).cipher
  · refine Entry.In.mono ?_ detects.space
    refine closed.cipher_in_of_held hZ (closed.growsTo.wholeOrShort closed.saturated Z) inside ?_ held
    exact fun g c isolates interior => h.detached_le_ker detached le isolates interior fun yes => (complete yes).elim

/-- A new kept entry passes its test. -/
theorem passes (h : A.CutsBack R keeps) (closed : A.Closed F) (detached : AllDetached R keeps cell) (le : K ≤ A.space)
    (kept : Kept R keeps w) (new : w ∉ A.rounds) :
    ∃ back, ∀ u, IsLeafTest R keeps w back u → Probe F K R cell u := by
  obtain ⟨f, detects⟩ := closed.exists_detects w
  obtain ⟨back, answer⟩ := h.exists_answer kept new detects
  refine ⟨back, fun u test => ?_⟩
  refine ⟨f, le.trans detects.space, fun w' hw' p => ?_, h.held_in_ker closed detached le kept new detects⟩
  obtain kept' | ⟨Z, complete, j, rfl, cut⟩ := kept_or_cut keeps hw'
  · rw [detached.kept w' kept', test.kept w' kept', answer w' kept']
  rw [detached.cut Z complete j cut, test.cut Z complete j cut]
  split_ifs with through
  · have marks := h.marks kept new detects complete through
    exact marks.detach_word (net.not_erases_leaf (kept.2 Z complete _ through)) j p
  · exact (detects.in_ker (h.anchors complete).touches through).detach _ j p

end Database.CutsBack

/-- An entry of the normal form fails its test, since it is not useless. -/
theorem Database.NormalForm.fails (normal : I.NormalForm F K) (kept : ∀ w ∈ I.rounds, Kept R keeps w)
    (detached : AllDetached R keeps cell) (hw : w ∈ I.rounds) {back : Bool} {u : net.Round V → net.roundShape.Part → F2}
    (test : IsLeafTest R keeps w back u) : ¬ Probe F K R cell u := by
  rintro ⟨f, known, value, kills⟩
  have present : (I.withSpace K).Sub (withHeld F K (cell '' R)) :=
    normal.stripped.sub_withHeld normal.toPresents fun w hw => ⟨w, (kept w hw).1, detached.kept w (kept w hw)⟩
  have outside : K ⊔ spanOf I.ciphers ≤ ker f := sup_le known (spanOf_le.2 fun e he => kills e (present.ciphers he))
  refine normal.stripped.rounds w hw (useless_of_values (back := back) outside hw fun w' hw' p => ?_)
  rw [← test.kept w' (kept w' hw'), ← value w' (kept w' hw').1, detached.kept w' (kept w' hw')]

/-- **In place of Lemma 11.11 (c), case (i).** The old table is generated by the kept entries whose answers fail the
test. -/
theorem Generic.recover (hF : Generic F) (hK : K.FG) {z : Point net.roundShape V} (hz : z.In K)
    (hR : R = ideal F (F.learn K z)) (detached : AllDetached R (keepsOf F K R) cell)
    {u : net.Round V → Bool → net.Round V → net.roundShape.Part → F2}
    (tests : ∀ w, Kept R (keepsOf F K R) w → ∀ back, IsLeafTest R (keepsOf F K R) w back (u w back)) :
    generated F {w | Kept R (keepsOf F K R) w ∧ ∀ back, ¬ Probe F K R cell (u w back)} = ideal F K := by
  obtain ⟨U, le, closed⟩ := hF.exists_ideal hK
  have grows : (Database.mk U (ideal F K) (idealCiphers F K)).GrowsTo F R := by
    rw [hR, hF.ideal_learn hK hz]
    exact (closed.growsTo.insert (hz.mono le)).generated
  apply Set.Subset.antisymm
  · -- Every new entry is removed.
    refine generated_subset (fun w ⟨kept, fails⟩ => by_contra fun new => ?_) saturated_ideal
    have cuts := hF.cutsBack hK closed le (hF.noUseless_ideal hK) grows
    obtain ⟨back, passes⟩ := cuts.passes closed detached le kept new
    exact fails back (passes _ (tests w kept back))
  · -- No entry of the normal form is removed.
    obtain ⟨I, normal⟩ := hF.exists_normalForm hK
    have sub : I.rounds ⊆ R := (normal.ideal_eq ▸ subset_generated : I.rounds ⊆ ideal F K).trans grows.base
    have kept (w) (hw : w ∈ I.rounds) := hF.kept_of_normalForm hK normal grows.finite sub hw
    rw [normal.ideal_eq]
    exact generated_mono fun w hw => ⟨kept w hw, fun back => normal.fails kept detached hw (tests w (kept w hw) back)⟩

end QuantumIdealCipher
