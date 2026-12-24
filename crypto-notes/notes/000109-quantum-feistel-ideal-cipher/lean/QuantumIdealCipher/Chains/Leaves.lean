import QuantumIdealCipher.Chains.Fresh
import QuantumIdealCipher.Chains.Probes

/-! # After the cuts, the new entries that remain are useless

Let each completed cycle be cut back to something between its old chain and that chain with its two neighbours. A new
entry that survives is then next to a chain on every cycle through it, and what was kept of that cycle shows on which
side. So the simulator knows exactly in which words its answer occurs. This takes the place of Lemma 11.11 (b). -/

noncomputable section
namespace QuantumIdealCipher
open Classical LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {Z : Cycle F} {R : Set (net.Round V)} {keeps : Cycle F → ℕ → Prop} {f : V →ₗ[F2] F2} {c : ℕ} {w : net.Round V}
  {j : Fin net.r}

/-! ## Functionals on coordinates and on cells -/

/-- A functional that detects one coordinate detects the words in which it occurs. -/
theorem Trace.round_word_of_coordinates {t : Trace net V} (mask : f t.mask = 0)
    (x : ∀ c', f (t.x c') = if c' = c then 1 else 0) (j : Fin net.r) (p : net.roundShape.Part) :
    f ((t.round j).word p) = net.occurs c j p := by
  have single : t.map f = .single t.key c 1 := Trace.ext rfl mask (funext x)
  have image : (t.round j).map f = (Trace.single t.key c 1).round j := by rw [map_round, single]
  exact congrArg (·.word p) image

/-- Conversely, the values of a linear map on the round entries determine its values on the coordinates. -/
theorem Trace.coordinates_of_round_words {V' : Type} [AddCommGroup V'] [Module F2 V'] {f : V →ₗ[F2] V'}
    {t : Trace net V} {t' : Trace net V'} (h : ∀ j p, f ((t.round j).word p) = (t'.round j).word p) :
    (net.d = 1 → f t.mask = t'.mask) ∧ ∀ c < net.r + net.d, f (t.x c) = t'.x c := by
  have := net.bounds
  have same (j) : (t.map f).round j = ({ t' with key := t.key } : Trace net V').round j :=
    (t.map_round f j).symm.trans (Entry.ext rfl (funext (h j)))
  have start := agreeAt_of_rounds (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl (same _) (same _)
  refine ⟨start.mask, fun c lt => ?_⟩
  obtain ⟨i, hi, low, high⟩ := net.exists_level lt
  have agree := along_all_rounds (fun j => agreeAt_succ_iff (same j)) (show 1 ≤ net.r by omega) hi start
  exact agree.x c low high

/-- An entry is useless if a functional has the value 1 on its answer and 0 on all other words. -/
theorem useless_of_values {K : Submodule F2 V} {back : Bool} (known : K ≤ ker f) (hw : w ∈ R)
    (value : ∀ w' ∈ R, ∀ p, f (w'.word p) = if w' = w ∧ p = net.roundShape.answered back 0 then 1 else 0) :
    Useless K R w := by
  refine ⟨back, fun l => ?_⟩
  obtain rfl : l = 0 := Subsingleton.elim _ _
  exact ⟨f, known, (value w hw _).trans (ite_eq_left ⟨rfl, rfl⟩),
    fun w' hw' p ne => (value w' hw' p).trans (ite_eq_right fun h => ne (Prod.ext h.1 h.2))⟩

omit [Module F2 V] in
theorem kept_or_cut (keeps : Cycle F → ℕ → Prop) (hw : w ∈ R) :
    Kept R keeps w ∨ ∃ Z ∈ cycles F R, ∃ j : Fin net.r, Z.round j = w ∧ ¬ keeps Z j :=
  or_iff_not_imp_right.2 fun none =>
    ⟨hw, fun Z complete j same => by_contra fun cut => none ⟨Z, complete, j, same, cut⟩⟩

namespace Database

/-- A boundary variable occurs only on the cycles through its entry. -/
theorem Detects.in_ker (hf : A.Detects F f w) (hZ : Z.Touches A.space) (off : Z.round w.tag.1 ≠ w) : Z.In (ker f) :=
  ⟨hf.space hZ.mask, fun c => hf.zero Z hZ c fun _ same => (off (same ▸ rfl)).elim⟩

/-! ## The kept entries -/

/-- Of each completed cycle, the old chain is kept, and at most its two neighbours besides. -/
structure CutsBack (A : Database net V) (R : Set (net.Round V)) (keeps : Cycle F → ℕ → Prop) : Prop
    extends A.GrowsTo F R where
  near : ∀ Z ∈ cycles F R, Z ∉ cycles F A.rounds → ∀ j : Fin net.r, keeps Z j → (A.chain Z).NearRound j
  old : ∀ Z ∈ cycles F R, Z ∉ cycles F A.rounds → ∀ j : Fin net.r, Z.round j ∈ A.rounds → keeps Z j

namespace CutsBack

theorem near_of_keeps (h : A.CutsBack R keeps) (complete : Z ∈ cycles F R) (kept : keeps Z j) :
    (A.chain Z).NearRound j := by
  by_cases old : Z ∈ cycles F A.rounds
  · exact .inl ((h.admissible.round_mem_iff (h.anchors complete).touches).1 (old j))
  · exact h.near Z complete old j kept

/-- Every kept entry has a known point. -/
theorem point_of_kept (h : A.CutsBack R keeps) (kept : Kept R keeps w) : ∃ back, (w.point back).In A.space := by
  obtain known | ⟨Z, complete, anchors, j, rfl⟩ := h.origin w kept.1
  · exact known
  · exact h.admissible.point_of_near anchors.touches (h.near_of_keeps complete (kept.2 Z complete j rfl))

/-- So it is on a chain or next to one. -/
theorem exists_near (h : A.CutsBack R keeps) (kept : Kept R keeps w) :
    ∃ (Z : Cycle F) (j : Fin net.r), Z.Touches A.space ∧ Z.round j = w ∧ (A.chain Z).NearRound j := by
  obtain ⟨back, point⟩ := h.point_of_kept kept
  obtain ⟨Z, hZ, j, rfl⟩ := mem_roundsOf_touching (h.mem kept.1) point
  exact ⟨Z, j, hZ, rfl, h.admissible.near_of_point hZ point⟩

/-- Among the kept entries, the variable of a new one occurs only as its answer. -/
theorem exists_answer (h : A.CutsBack R keeps) (kept : Kept R keeps w) (new : w ∉ A.rounds) (hf : A.Detects F f w) :
    ∃ back, ∀ w', Kept R keeps w' →
      ∀ p, f (w'.word p) = if w' = w ∧ p = net.roundShape.answered back 0 then 1 else 0 := by
  obtain ⟨Z, j, hZ, rfl, near⟩ := h.exists_near kept
  obtain ⟨back, point, answer⟩ := h.admissible.detects_answer hZ hf near new
  refine ⟨back, fun w' kept' p => ?_⟩
  obtain rfl | other := eq_or_ne w' (Z.round j)
  · obtain ⟨i, rfl⟩ | ⟨l, rfl⟩ := net.roundShape.asked_or_answered back p
    · rw [ite_eq_right fun h => Shape.asked_ne_answered _ _ _ h.2]
      exact point i
    · rw [Subsingleton.elim l 0, ite_eq_left ⟨rfl, rfl⟩]
      exact answer
  · obtain ⟨Z', j', hZ', rfl, near'⟩ := h.exists_near kept'
    rw [ite_eq_right fun h => other h.1]
    exact h.admissible.near_in_ker hf hZ' near' other p

/-- The kept rounds show which coordinate a new entry determines. -/
theorem boundary (h : A.CutsBack R keeps) (complete : Z ∈ cycles F R) (kept : keeps Z j) (new : Z.round j ∉ A.rounds) :
    (A.chain Z).Boundary j (net.leafCoordinate (keeps Z) j) := by
  have := net.bounds
  obtain ⟨hZ, nonempty⟩ := h.anchors complete
  have := (h.admissible.isChain hZ).short
  have keptOnChain (i) (hi : i < net.r ∧ (A.chain Z).HasRound i) : keeps Z i :=
    h.old Z complete (fun old => new (old j)) ⟨i, hi.1⟩ ((h.admissible.isChain hZ).round _ hi.2)
  have cutBeyond (i) (hi : i < net.r ∧ ¬ (A.chain Z).NearRound i) : ¬ keeps Z i :=
    fun kept => hi.2 (h.near_of_keeps (j := ⟨i, hi.1⟩) complete kept)
  obtain right | left := (h.near_of_keeps complete kept).resolve_left (mt (h.admissible.round_mem_iff hZ).2 new)
  · refine .inl ⟨right, ite_eq_right ?_⟩
    rintro (⟨_, next⟩ | ⟨_, previous⟩)
    exacts [cutBeyond _ (by omega) next, previous (keptOnChain _ (by omega))]
  · refine .inr ⟨left, ite_eq_left ?_⟩
    by_cases lt : j + 1 < net.r
    exacts [.inl ⟨lt, keptOnChain _ (by omega)⟩, .inr ⟨by omega, cutBeyond _ (by omega)⟩]

theorem marks (h : A.CutsBack R keeps) (kept : Kept R keeps w) (new : w ∉ A.rounds) (hf : A.Detects F f w)
    (complete : Z ∈ cycles F R) (through : Z.round w.tag.1 = w) : Z.Marks f (net.leafCoordinate (keeps Z) w.tag.1) :=
  hf.marks Z (h.anchors complete).touches _ _ through
    (h.boundary complete (kept.2 Z complete _ through) (by rwa [through]))

end CutsBack
end Database
end QuantumIdealCipher
