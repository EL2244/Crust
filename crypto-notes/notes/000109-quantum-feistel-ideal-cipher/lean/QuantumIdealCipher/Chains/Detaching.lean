import QuantumIdealCipher.Chains.Leaves

/-! # Testing a coordinate without touching the cipher's table

A coordinate in the middle of a cycle does not occur in its cipher entry, and is tested directly. For a coordinate at
one end, the other end is erased first. If that end is free, the cipher entry is dropped and the test is accurate. If
not, the entry stays, and the test fails.

So the tests are sound (`Generic.free_of_testsFree`), and they find the interior coordinates of a completion
(`GrowsTo.testsFree`). -/

noncomputable section
namespace QuantumIdealCipher
open Classical LinearMap Database
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {Z : Cycle F} {R : Set (net.Round V)} {K U W : Submodule F2 V} {f : V →ₗ[F2] F2} {c : ℕ} {direction : Option Bool}
  {back : Bool}

/-! ## Which coordinates are erased -/

namespace Network

theorem not_erases_none (c : ℕ) : ¬ net.Erases none c := by simp [Erases]

/-- A query erases the vertex at the other end. -/
theorem erases_iff (lt : c < net.r + net.d) :
    net.Erases (some back) c ↔ net.outer (!back) ≤ c ∧ c < net.outer (!back) + net.d := by
  cases back <;> simp [Erases, outer, lt]

theorem not_erases_near (low : net.outer back ≤ c) (high : c < net.outer back + net.d) :
    ¬ net.Erases (some back) c := by
  have := net.bounds
  cases back <;> simp [Erases, outer] at low high ⊢ <;> omega

/-- The query for the test of a coordinate is made from the end where that coordinate is. -/
theorem near_of_detachFor (h : net.detachFor c = some back) (lt : c < net.r + net.d) :
    net.outer back ≤ c ∧ c < net.outer back + net.d := by
  unfold detachFor at h
  split_ifs at h <;> cases h <;> simp [outer] <;> omega

theorem not_erases_detachFor (net : Network) (c : ℕ) : ¬ net.Erases (net.detachFor c) c := by
  have := net.bounds
  unfold detachFor
  split_ifs <;> simp [Erases] <;> omega

theorem not_erases_leaf (net : Network) {kept : ℕ → Prop} {j : Fin net.r} (h : kept j) :
    ¬ net.Erases (net.detachKept kept) (net.leafCoordinate kept j) := by
  have : j ≤ net.leafCoordinate kept j ∧ net.leafCoordinate kept j ≤ j + net.d := by
    unfold leafCoordinate
    split_ifs <;> omega
  unfold detachKept
  split_ifs with low high
  · have := low j j.2 h
    simpa [Erases] using (by omega : net.leafCoordinate kept j < net.r)
  · have := high j j.2 h
    simpa [Erases] using (by omega : net.d ≤ net.leafCoordinate kept j)
  · exact not_erases_none _

end Network

theorem Trace.round_in {t : Trace net V} (mask : t.mask ∈ U) (x : ∀ c, t.x c ∈ U) (j : Fin net.r) :
    (t.round j).In U := by
  simp only [round_in_iff, Entry.sideWord, Trace.round_word, Trace.side]
  split_ifs
  exacts [⟨x _, U.add_mem (x _) (x _)⟩, ⟨U.add_mem (x _) mask, x _⟩]

/-- The words of a trace can be computed from its round entries. -/
theorem Trace.mem_of_rounds {t : Trace net V} (h : ∀ j, (t.round j).In U) :
    (net.d = 1 → t.mask ∈ U) ∧ ∀ c < net.r + net.d, t.x c ∈ U := by
  let zero : Trace net (V ⧸ U) := ⟨default, 0, 0⟩
  simpa [zero] using coordinates_of_round_words (f := U.mkQ) (t := t) (t' := zero) fun j p =>
    ((Submodule.Quotient.mk_eq_zero U).2 (h j p)).trans (round_in (U := ⊥) (t := zero) rfl (fun _ => rfl) j p).symm

namespace Cycle

/-! ## The cells of a detached cycle -/

omit [Module F2 V] in
theorem detach_x_of_erases (h : net.Erases direction c) : (Z.detach direction).x c = 0 := ite_eq_left h

omit [Module F2 V] in
theorem detach_x_of_not_erases (h : ¬ net.Erases direction c) : (Z.detach direction).x c = Z.x c := ite_eq_right h

theorem detach_round_in (mask : Z.mask ∈ U) (x : ∀ c, ¬ net.Erases direction c → Z.x c ∈ U) (j : Fin net.r) :
    ((Z.detach direction).round j).In U := by
  refine Trace.round_in (t := Z.detach direction) mask (fun c => ?_) j
  by_cases erased : net.Erases direction c
  · exact (Z.detach_x_of_erases erased).symm ▸ U.zero_mem
  · exact (Z.detach_x_of_not_erases erased).symm ▸ x c erased

theorem In.detach (h : Z.In U) (direction : Option Bool) (j : Fin net.r) : ((Z.detach direction).round j).In U :=
  detach_round_in h.mask (fun c _ => h.x c) j

theorem Marks.detach_word (h : Z.Marks f c) (stays : ¬ net.Erases direction c) (j : Fin net.r)
    (p : net.roundShape.Part) : f (((Z.detach direction).round j).word p) = net.occurs c j p := by
  refine Trace.round_word_of_coordinates (t := Z.detach direction) h.mask (fun c' => ?_) j p
  by_cases erased : net.Erases direction c'
  · rw [detach_x_of_erases erased, map_zero, ite_eq_right fun (same : c' = c) => stays (same ▸ erased)]
  · rw [detach_x_of_not_erases erased, h.x]

/-- `W` contains `K`, the entries of `R` off the cycle, and the words of the cycle that are not erased. -/
structure RestIn (Z : Cycle F) (direction : Option Bool) (K : Submodule F2 V) (R : Set (net.Round V))
    (W : Submodule F2 V) : Prop where
  space : K ≤ W
  rounds : ∀ w ∈ R, (∀ j, Z.round j ≠ w) → w.In W
  mask : Z.mask ∈ W
  x : ∀ c, ¬ net.Erases direction c → Z.x c ∈ W

/-- These words are known while the cycle is detached. -/
theorem restIn_detached (complete : Z ∈ cycles F R) :
    Z.RestIn direction K R (K ⊔ spanOf (Z.detachedCell direction '' R)) := by
  have cells {w} (hw : w ∈ R) : (Z.detachedCell direction w).In (K ⊔ spanOf (Z.detachedCell direction '' R)) :=
    (in_spanOf (Set.mem_image_of_mem _ hw)).mono le_sup_right
  have onCycle (j) : Z.detachedCell direction (Z.round j) = (Z.detach direction).round j := ite_eq_left rfl
  obtain ⟨mask, x⟩ := Trace.mem_of_rounds (t := Z.detach direction) fun j => onCycle j ▸ cells (complete j)
  refine ⟨le_sup_left, fun w hw off => ?_, net.d_eq.elim mask fun d => Z.mask_eq d ▸ zero_mem _, fun c stays => ?_⟩
  · exact (ite_eq_right (off _) : Z.detachedCell direction w = w) ▸ cells hw
  · obtain inside | beyond := Nat.lt_or_ge c (net.r + net.d)
    exacts [Z.detach_x_of_not_erases stays ▸ x c inside, Z.x_eq c beyond ▸ zero_mem _]

namespace RestIn

/-- And nothing else is. -/
theorem detached_le (h : Z.RestIn direction K R W) : K ⊔ spanOf (Z.detachedCell direction '' R) ≤ W := by
  refine sup_le h.space (spanOf_le.2 ?_)
  rintro _ ⟨w, hw, rfl⟩
  unfold detachedCell
  split_ifs with through
  · exact detach_round_in h.mask h.x _
  · exact h.rounds w hw fun j same => through (same ▸ rfl)

/-- With the erased coordinates they give the whole table. -/
theorem restore (h : Z.RestIn direction K R W) (le : W ≤ U)
    (erased : ∀ c < net.r + net.d, net.Erases direction c → Z.x c ∈ U) : K ⊔ spanOf R ≤ U := by
  refine sup_le (h.space.trans le) (spanOf_le.2 fun w hw => ?_)
  by_cases through : ∃ j, Z.round j = w
  · obtain ⟨j, rfl⟩ := through
    refine round_in (le h.mask) fun c _ _ => ?_
    by_cases gone : net.Erases direction c
    exacts [erased c (by omega) gone, le (h.x c gone)]
  · exact (h.rounds w hw (not_exists.1 through)).mono le

theorem point (h : Z.RestIn (some back) K R W) : (Z.cipher.point back).In W :=
  cipher_point_in_iff.2 ⟨h.mask, fun c low high => h.x c (Network.not_erases_near low high)⟩

/-- Detaching one cycle leaves the other entries in the cipher's table. -/
theorem held_subset (h : Z.RestIn (some back) K R W) :
    F.cipher.held (K ⊔ spanOf R) ⊆ insert Z.cipher (F.cipher.held W) := by
  have le : K ⊔ spanOf R ≤ F.cipher.learn W (Z.cipher.point back) :=
    h.restore Oracle.le_learn fun c lt erased => ((Network.erases_iff lt).1 erased).elim x_mem_learn
  have sub := Oracle.held_mono (O := F.cipher) le
  rwa [F.cipher.held_learn net.bounds.1 h.point, Oracle.entryAt_point Z.cipher_mem] at sub

/-- If the cipher entry has been dropped, the erased coordinates are independent of everything. So a functional can
take any values on them. -/
theorem exists_values (h : Z.RestIn (some back) K R W) (finite : (F.cipher.held W).Finite)
    (dropped : Z.cipher ∉ F.cipher.held W) (value : ℕ → F2) :
    ∃ g : V →ₗ[F2] F2, W ⊔ spanOf (F.cipher.held W) ≤ ker g ∧
      ∀ c < net.r + net.d, net.Erases (some back) c → g (Z.x c) = value c := by
  have entry := Oracle.entryAt_point Z.cipher_mem back
  have free := Oracle.free_answer h.point finite (by rwa [entry])
  rw [entry] at free
  choose g known one zero using free
  have kills (l) : W ⊔ spanOf (F.cipher.held W) ≤ ker (g l) := sup_le (known l) <| spanOf_le.2 fun e he p =>
    zero l e (.inr he) p fun same => dropped ((Prod.mk.inj same).1 ▸ he)
  have dual (l l' : Fin net.d) : g l (Z.x (net.outer (!back) + l')) = if l = l' then 1 else 0 := by
    rw [← Z.cipher_answer]
    split_ifs with same
    · exact same ▸ one l
    · exact zero l _ (.inl rfl) _ fun h => same (Shape.answered_injective _ (congrArg Prod.snd h)).symm
  refine ⟨∑ l : Fin net.d, value (net.outer (!back) + l) • g l, fun v hv => ?_, fun c lt erased => ?_⟩
  · simp [LinearMap.sum_apply, fun l => mem_ker.1 (kills l hv)]
  · obtain ⟨low, high⟩ := (Network.erases_iff lt).1 erased
    obtain ⟨l, rfl⟩ : ∃ l : Fin net.d, net.outer (!back) + l = c :=
      ⟨⟨c - net.outer (!back), by omega⟩, Nat.add_sub_cancel' low⟩
    simp [LinearMap.sum_apply, dual]

end RestIn

/-! ## The tests are sound -/

/-- `f` is a witness for the coordinate `c`, as far as can be seen while the cycle is detached and the cipher's table
holds `H`. -/
structure PartialWitness (Z : Cycle F) (direction : Option Bool) (K : Submodule F2 V) (R : Set (net.Round V))
    (H : Set (net.Cipher V)) (c : ℕ) (f : V →ₗ[F2] F2) : Prop where
  space : K ≤ ker f
  rounds : ∀ w ∈ R, (∀ j, Z.round j ≠ w) → w.In (ker f)
  ciphers : ∀ e ∈ H, e.In (ker f)
  mask : net.d = 1 → f Z.mask = 0
  x : ∀ c' < net.r + net.d, ¬ net.Erases direction c' → f (Z.x c') = if c' = c then 1 else 0

/-- This is what a test shows if it passes. -/
theorem TestsFree.exists_partialWitness (passes : Z.TestsFree K R c) (complete : Z ∈ cycles F R) :
    ∃ f, Z.PartialWitness (net.detachFor c) K R
      (F.cipher.held (K ⊔ spanOf (Z.detachedCell (net.detachFor c) '' R))) c f := by
  obtain ⟨f, space, value, ciphers⟩ := passes
  obtain ⟨mask, x⟩ :=
    Trace.coordinates_of_round_words (f := f) (t := Z.detach (net.detachFor c)) (t' := .single default c 1)
      fun j p => by simpa [detachedCell, Network.occurs] using value _ (complete j) p
  refine ⟨f, space, fun w hw off p => ?_, ciphers, mask, fun c' lt stays => Z.detach_x_of_not_erases stays ▸ x c' lt⟩
  simpa [detachedCell, off] using value w hw p

/-- For an erased coordinate there is nothing to see. -/
theorem partialWitness_zero {H : Set (net.Cipher V)} (erased : net.Erases direction c) :
    Z.PartialWitness direction K R H c 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
    fun c' _ stays => (ite_eq_right fun (same : c' = c) => stays (same ▸ erased)).symm⟩

end Cycle

/-- The round entries `R`, with the cipher entries that the compressed oracle holds beside them. -/
@[reducible] def withHeld (F : Oracle net.roundShape V) (K : Submodule F2 V) (R : Set (net.Round V)) : Database net V :=
  ⟨K, R, F.cipher.held (K ⊔ spanOf R)⟩

theorem complete_withHeld (complete : Z ∈ cycles F R) : (withHeld F K R).Complete Z := by
  have known : Z.In (K ⊔ spanOf R) := Cycle.in_of_rounds fun j => (in_spanOf (complete j)).mono le_sup_right
  exact ⟨complete, Oracle.mem_held_of_in net.bounds.1 Z.cipher_mem known.cipher⟩

namespace Cycle.PartialWitness

/-- If nothing was erased, a partial witness is a witness. -/
theorem free_of_attached (h : Z.PartialWitness none K R (F.cipher.held W) c f) (rest : Z.RestIn none K R W)
    (lt : c < net.r + net.d) : (withHeld F K R).FreeCoordinate Z c := by
  have le : K ⊔ spanOf R ≤ W := rest.restore le_rfl fun c _ erased => (Network.not_erases_none c erased).elim
  exact ⟨f, .of_values lt h.mask fun c' lt' => h.x c' lt' (Network.not_erases_none c'), h.space, h.rounds,
    fun e he _ => h.ciphers e (Oracle.held_mono le he)⟩

/-- If the cipher entry has been dropped, a partial witness can be corrected on the erased coordinates. -/
theorem free_of_dropped (h : Z.PartialWitness (some back) K R (F.cipher.held W) c f) (rest : Z.RestIn (some back) K R W)
    (finite : (F.cipher.held W).Finite) (dropped : Z.cipher ∉ F.cipher.held W) (lt : c < net.r + net.d) :
    (withHeld F K R).FreeCoordinate Z c := by
  obtain ⟨g, kills, corrects⟩ := rest.exists_values finite dropped fun c' => (if c' = c then 1 else 0) - f (Z.x c')
  have same {v} (hv : v ∈ W ⊔ spanOf (F.cipher.held W)) : (f + g) v = f v := by simp [mem_ker.1 (kills hv)]
  have sameOnW {v} (hv : v ∈ W) : (f + g) v = f v := same (Submodule.mem_sup_left hv)
  refine ⟨f + g, {
    toMarks := .of_values lt (fun d => (sameOnW rest.mask).trans (h.mask d)) fun c' lt' => ?_
    space v hv := (sameOnW (rest.space hv)).trans (h.space hv)
    rounds w hw off p := (sameOnW (rest.rounds w hw off p)).trans (h.rounds w hw off p)
    ciphers e he other p := ?_ }⟩
  · by_cases erased : net.Erases (some back) c'
    · simp [corrects c' lt' erased]
    · exact (sameOnW (rest.x c' erased)).trans (h.x c' lt' erased)
  · have held : e ∈ F.cipher.held W := (rest.held_subset he).resolve_left other.symm
    exact (same (Submodule.mem_sup_right (in_spanOf held p))).trans (h.ciphers e held p)

/-- A coordinate of the cipher entry passes its test only if that entry has been dropped. -/
theorem dropped {H : Set (net.Cipher V)} (h : Z.PartialWitness (some back) K R H c f) (lt : c < net.r + net.d)
    (near : net.outer back ≤ c ∧ c < net.outer back + net.d) : Z.cipher ∉ H := by
  intro held
  have zero : f (Z.x c) = 0 := (cipher_point_in_iff.1 ((h.ciphers _ held).point back)).x c near.1 near.2
  simpa [zero] using h.x c lt (Network.not_erases_near near.1 near.2)

end Cycle.PartialWitness

/-- A coordinate that passes its test is free, and so are the coordinates that were erased for the test. -/
theorem Generic.free_of_testsFree (hF : Generic F) (hK : K.FG) (finite : R.Finite) (complete : Z ∈ cycles F R)
    (lt : c < net.r + net.d) (passes : Z.TestsFree K R c) :
    (withHeld F K R).FreeCoordinate Z c ∧
      ∀ c' < net.r + net.d, net.Erases (net.detachFor c) c' → (withHeld F K R).FreeCoordinate Z c' := by
  obtain ⟨f, witness⟩ := passes.exists_partialWitness complete
  have rest {direction} := Z.restIn_detached (direction := direction) (K := K) complete
  cases direction : net.detachFor c <;> rw [direction] at witness
  case none =>
    exact ⟨witness.free_of_attached rest lt, fun c' _ erased => (Network.not_erases_none c' erased).elim⟩
  case some back =>
    have heldFinite := hF.cipher_held_finite (hK.sup (spanOf_fg (finite.image (Z.detachedCell (some back)))))
    have dropped := witness.dropped lt (Network.near_of_detachFor direction lt)
    exact ⟨witness.free_of_dropped rest heldFinite dropped lt,
      fun c' lt' erased => (Cycle.partialWitness_zero erased).free_of_dropped rest heldFinite dropped lt'⟩

/-! ## The tests find the interior coordinates -/

/-- An interior coordinate passes its test, if the coordinates that are erased for it are interior too. -/
theorem Database.GrowsTo.testsFree (g : A.GrowsTo F R) (le : K ≤ A.space) (hZ : Z.Touches A.space) (c : ℕ)
    (interior : (A.chain Z).Interior c) (right : c < net.d → (A.chain Z).last + net.d < net.r)
    (left : net.r ≤ c → net.d < (A.chain Z).first) : Z.TestsFree K R c := by
  have := net.bounds
  have h := g.admissible
  let W := K ⊔ spanOf (Z.detachedCell (net.detachFor c) '' R)
  have offCycle {f c} (isolates : Z.Isolates A.space f c) (w) (hw : w ∈ R) (off : ∀ j, Z.round j ≠ w) :
      w.In (ker f) := by
    obtain ⟨Z', hZ', j, rfl⟩ := g.subset_extend hw
    exact (isolates.others Z' hZ' fun same => off j (same ▸ rfl)).round j
  have inside : W ≤ reach F A.space := Cycle.RestIn.detached_le
    ⟨le.trans le_reach, fun w hw _ => h.admissible_extend.rounds_in w (g.subset_extend hw), hZ.in_reach.mask,
      fun c _ => hZ.in_reach.x c⟩
  have forgotten {f c'} (isolates : Z.Isolates A.space f c') (erased : net.Erases (net.detachFor c) c') : W ≤ ker f :=
    Cycle.RestIn.detached_le ⟨le.trans isolates.space, offCycle isolates, isolates.mask,
      fun k stays => isolates.zero k fun same => stays (same ▸ erased)⟩
  -- If `c` is at one end, nobody knows the other end any more, and the cipher entry is dropped.
  have middle (held : Z.cipher ∈ F.cipher.held W) : net.d ≤ c ∧ c < net.r := by
    refine ⟨not_lt.1 fun low => ?_, not_le.1 fun high => ?_⟩
    · exact h.cipher_notMem_held hZ inside (.inr rfl) (by omega)
        (fun l _ f isolates => forgotten isolates (.inl ⟨ite_eq_left low, by omega⟩)) held
    · exact h.cipher_notMem_held hZ inside (.inl rfl) (by omega)
        (fun l _ f isolates => forgotten isolates (.inr ⟨(ite_eq_right (by omega)).trans (ite_eq_left high), by omega⟩)) held
  obtain ⟨f, isolates⟩ := h.exists_isolates hZ interior
  refine ⟨f, le.trans isolates.space, fun w hw p => ?_, fun e held => ?_⟩
  · dsimp only [Cycle.detachedCell]
    split_ifs with through
    · exact isolates.detach_word (net.not_erases_detachFor c) _ p
    · exact offCycle isolates w hw (fun j same => through (same ▸ rfl)) p
  · obtain ⟨Z', hZ', rfl⟩ := h.closed_extend.held_subset_ciphers inside held
    obtain rfl | other := eq_or_ne Z' Z
    exacts [(middle held).elim isolates.cipher_in, (isolates.others Z' hZ' other).cipher]

end QuantumIdealCipher
