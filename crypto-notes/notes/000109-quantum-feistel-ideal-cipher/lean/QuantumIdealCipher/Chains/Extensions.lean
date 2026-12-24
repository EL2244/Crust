import QuantumIdealCipher.Chains.Windows

/-! # Adding entries to a presentation

Adding entries whose points can be computed gives another presentation (`Presents.add`, for Lemma 10.9). Completing
every cycle with a known vertex gives a closed one (`Admissible.closed_extend`).

Doing so again and again exhausts the whole space. This tower of extensions takes the place of the paper's common
extension of two members of a class (Lemma 10.15): a fact is proved high up in the tower, where everything that it
mentions is known, and is carried down one step at a time (`Admissible.descend`). -/

noncomputable section
namespace QuantumIdealCipher
open LinearMap
variable {net : Network} {V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']
  {F : Oracle net.roundShape V} {A : Database net V} {Z : Cycle F} {R : Set (net.Round V)} {H : Set (net.Cipher V)}
  {U : Submodule F2 V}

/-! ## Entries that can be computed -/

/-- Each entry of `R` has a point in `U`, or is reached from a vertex in `U` along a cycle that is complete in `R`. -/
def Derived (F : Oracle net.roundShape V) (U : Submodule F2 V) (R : Set (net.Round V)) : Prop :=
  ∀ w ∈ R, (∃ back, (w.point back).In U) ∨ w ∈ roundsOf (cycles F R ∩ touching F U)

/-- The entries `H` answer queries to the cipher at points in `U`. -/
def Asked (F : Oracle net.roundShape V) (U : Submodule F2 V) (H : Set (net.Cipher V)) : Prop :=
  ∀ e ∈ H, e ∈ F.cipher.entries ∧ ∃ back, (e.point back).In U

theorem Derived.subset (h : Derived F U R) (mem : R ⊆ F.entries) : R ⊆ roundsOf (touching F U) := by
  intro w hw
  obtain ⟨back, point⟩ | ⟨Z, ⟨-, hZ⟩, onCycle⟩ := h w hw
  exacts [mem_roundsOf_touching (mem hw) point, ⟨Z, hZ, onCycle⟩]

theorem Asked.mono {U' : Submodule F2 V} (h : Asked F U H) (le : U ≤ U') : Asked F U' H :=
  fun e he => (h e he).imp_right fun ⟨back, point⟩ => ⟨back, point.mono le⟩

theorem Asked.finite (h : Asked F U H) (fg : U.FG) : H.Finite := by
  refine ((touching_finite (F := F) fg).image (·.cipher)).subset fun e he => ?_
  obtain ⟨mem, back, point⟩ := h e he
  obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher mem
  exact ⟨Z, Cycle.touches_of_cipher_point point, rfl⟩

/-- Whoever knows `U`, and can look up the entries of `R` by their points, knows all of `R`. -/
theorem Derived.spanOf_le (h : Derived F U R) {W : Submodule F2 V} (le : U ≤ W)
    (lookUp : ∀ w ∈ R, ∀ back, (w.point back).In W → w.In W) : spanOf R ≤ W := by
  refine QuantumIdealCipher.spanOf_le.2 fun w hw => ?_
  obtain ⟨back, point⟩ | ⟨Z, ⟨complete, i, hi, vertex⟩, j, rfl⟩ := h w hw
  · exact lookUp w hw back (point.mono le)
  have entry (j : Fin net.r) (back) (known : Z.VertexIn W (Network.near back j)) : (Z.round j).In W :=
    lookUp _ (complete j) back known.point
  have across (j : Fin net.r) : Z.VertexIn W (j + 1) ↔ Z.VertexIn W j :=
    ⟨fun known => (Cycle.vertexIn_succ_iff (entry j true known)).1 known,
      fun known => (Cycle.vertexIn_succ_iff (entry j false known)).2 known⟩
  exact entry j false (along_all_rounds across hi j.2.le (vertex.mono le))

/-- Two substitutions that make an entry true, and agree on its point, agree on its answer. -/
theorem Entry.in_eqLocus {σ : Shape} {O : Oracle σ V'} {e : Entry σ V} {φ ψ : V →ₗ[F2] V'} {back : Bool}
    (hψ : e.map ψ ∈ O.entries) (hφ : e.map φ ∈ O.entries) (point : (e.point back).In (eqLocus ψ φ)) :
    e.In (eqLocus ψ φ) := by
  have same : e.map ψ = e.map φ := Oracle.eq_of_same_point (b := back) hψ hφ (Point.ext rfl rfl (funext point))
  exact congrFun (congrArg Entry.word same)

/-- An arc of entries with no window has at most three of them (for Even–Mansour, two). -/
theorem Arc.short_of_no_window {α : Arc net} (onArc : ∀ j : Fin net.r, α.HasRound j → Z.round j ∈ R)
    (no : ¬ Z.HasWindow R) : α.Short (net.d + 1) := by
  have := net.bounds
  by_contra long
  by_cases lt : α.first.val < net.r
  · exact no ⟨⟨α.first, lt⟩, fun j (_ : net.InWindow α.first j) => onArc j (by omega)⟩
  · exact no ⟨⟨0, by omega⟩, fun j (_ : net.InWindow 0 j) => onArc j (by omega)⟩

namespace Database

/-- The database with the round entries `R`, which include the old ones, and the further cipher entries `H`. -/
@[reducible] def add (A : Database net V) (R : Set (net.Round V)) (H : Set (net.Cipher V)) : Database net V :=
  ⟨A.space ⊔ spanOf R ⊔ spanOf H, R, A.ciphers ∪ H⟩

theorem le_add_space : A.space ≤ (A.add R H).space := le_sup_left.trans le_sup_left

/-- Adding entries that can be computed gives another presentation. -/
theorem Presents.add (h : A.Presents F) (base : A.rounds ⊆ R) (mem : R ⊆ F.entries) (derived : Derived F A.space R)
    (asked : Asked F (A.space ⊔ spanOf R) H) : (A.add R H).Presents F where
  fg := by
    have finite : R.Finite := (roundsOf_finite (touching_finite h.fg)).subset (derived.subset mem)
    have fg : (A.space ⊔ spanOf R).FG := h.fg.sup (spanOf_fg finite)
    exact fg.sup (spanOf_fg (asked.finite fg))
  rounds_mem := mem
  rounds_in _ hw := (in_spanOf hw).mono (le_sup_right.trans le_sup_left)
  ciphers_mem := Set.union_subset h.ciphers_mem fun e he => (asked e he).1
  ciphers_in := by
    rintro e (old | new)
    exacts [(h.ciphers_in e old).mono le_add_space, (in_spanOf new).mono le_sup_right]
  generates U le := h.generates U (le_add_space.trans le)
  universal V' _ _ F' φ holds := by
    -- Extend `φ` from the old database. The extension agrees with `φ` on the new entries too, one after another.
    obtain ⟨ψ, same, all⟩ :=
      h.universal V' F' φ ⟨fun w hw => holds.rounds w (base hw), fun e he => holds.ciphers e (.inl he)⟩
    have old : A.space ≤ eqLocus ψ φ := same
    have rounds : spanOf R ≤ eqLocus ψ φ :=
      derived.spanOf_le old fun w hw _ => Entry.in_eqLocus (all w (mem hw)) (holds.rounds w hw)
    have ciphers : spanOf H ≤ eqLocus ψ φ := by
      refine spanOf_le.2 fun e he => ?_
      obtain ⟨mem, back, point⟩ := asked e he
      obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher mem
      exact Entry.in_eqLocus (Trace.map_cipher_mem fun j => all _ (Z.round_mem j)) (holds.ciphers _ (.inr he))
        (point.mono (sup_le old rounds))
    exact ⟨ψ, sup_le (sup_le old rounds) ciphers, all⟩

/-! ## Completing every chain -/

/-- The database with every cycle that has a known vertex completed. -/
def extend (A : Database net V) (F : Oracle net.roundShape V) : Database net V :=
  ⟨reach F A.space, roundsOf (touching F A.space), (·.cipher) '' touching F A.space⟩

theorem cipher_mem_extend : Z.cipher ∈ (A.extend F).ciphers ↔ Z.Touches A.space :=
  ⟨fun ⟨_, hZ', same⟩ => Cycle.eq_of_cipher same ▸ hZ', fun hZ => ⟨Z, hZ, rfl⟩⟩

theorem mem_cycles_extend (hZ : Z.Touches A.space) : Z ∈ cycles F (A.extend F).rounds := fun j => ⟨Z, hZ, j, rfl⟩

theorem Presents.rounds_subset_extend (h : A.Presents F) : A.rounds ⊆ (A.extend F).rounds :=
  fun w hw => mem_roundsOf_touching (h.rounds_mem hw) ((h.rounds_in w hw).point false)

theorem Presents.touches_of_cipher (h : A.Presents F) (mem : Z.cipher ∈ A.ciphers) : Z.Touches A.space :=
  Cycle.touches_of_cipher_point ((h.ciphers_in _ mem).point false)

theorem Presents.ciphers_subset_extend (h : A.Presents F) : A.ciphers ⊆ (A.extend F).ciphers := by
  intro e he
  obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.ciphers_mem he)
  exact cipher_mem_extend.2 (h.touches_of_cipher he)

theorem Presents.admissible_extend (h : A.Presents F) : (A.extend F).Admissible F := by
  refine ⟨?_, fun Z mem => .inl (mem_cycles_extend (cipher_mem_extend.1 mem))⟩
  have inside : ∀ e ∈ (A.extend F).ciphers, e.In (reach F A.space) := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact (Cycle.Touches.in_reach hZ).cipher
  have same : A.add (A.extend F).rounds (A.extend F).ciphers = A.extend F :=
    congrArg₂ (Database.mk · _ ·) (sup_eq_left.2 (spanOf_le.2 inside)) (Set.union_eq_right.2 h.ciphers_subset_extend)
  rw [← same]
  refine h.add h.rounds_subset_extend (roundsOf_subset.2 fun Z _ => Z.round_mem) ?_ ?_
  · exact fun w ⟨Z, hZ, onCycle⟩ => .inr ⟨Z, ⟨mem_cycles_extend hZ, hZ⟩, onCycle⟩
  · rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨Z.cipher_mem, false, (inside _ ⟨Z, hZ, rfl⟩).point false⟩

/-- A chain with a window passes through the cipher entry, or has a window that does not. -/
theorem Admissible.window_cases (h : A.Admissible F) (window : Z.HasWindow A.rounds) : Z.cipher ∈ A.ciphers ∨
    ∃ s, s + net.d + 2 ≤ net.r ∧ ∀ j : Fin net.r, s ≤ j → j < s + net.d + 2 → Z.round j ∈ A.rounds := by
  have := net.bounds
  have hZ := window.touches h.rounds_in
  obtain ⟨s, window⟩ := window
  by_cases fits : s + net.d + 2 ≤ net.r
  · exact .inr ⟨s, fits, fun j low high => window j (.inl ⟨low, high⟩)⟩
  by_cases wraps : (A.chain Z).Wraps
  · exact .inl ((h.isChain hZ).wraps wraps)
  -- The chain has the first round and the last, and avoids the cipher. So it has all rounds.
  have onChain (j) (lt : j < net.r) (inside : net.InWindow s j) : (A.chain Z).HasRound j :=
    (h.round_mem_iff hZ).1 (window ⟨j, lt⟩ inside)
  have first := onChain 0 (by omega) (by omega)
  have last := onChain (net.r - 1) (by omega) (by omega)
  exact .inr ⟨0, by omega, fun j _ _ => (h.isChain hZ).round j (by omega)⟩

/-- A window among the entries of the completed chains is on one of these chains. -/
theorem Admissible.touches_of_window (h : A.Admissible F) (window : Z.HasWindow (A.extend F).rounds) :
    Z.Touches A.space := by
  obtain cipher | ⟨s, fits, straight⟩ := h.admissible_extend.window_cases window
  exacts [cipher_mem_extend.1 cipher, h.touches_of_straight_window fits straight]

theorem Admissible.closed_extend (h : A.Admissible F) : (A.extend F).Closed F where
  toAdmissible := h.admissible_extend
  saturated _ window := mem_cycles_extend (h.touches_of_window window)
  cipher _ complete := cipher_mem_extend.2 (h.touches_of_window (hasWindow_of_mem_cycles complete))

/-! ## The tower of extensions -/

theorem tower_mono (U : Submodule F2 V) : Monotone fun n => (reach F)^[n] U :=
  Monotone.monotone_iterate_of_le_map (fun _ _ => reach_mono) le_reach

/-- Every word is known after finitely many extensions. -/
theorem Presents.exists_mem_tower (h : A.Presents F) (v : V) : ∃ n, v ∈ (reach F)^[n] A.space := by
  let T (n : ℕ) : Submodule F2 V := (reach F)^[n] A.space
  have succ (n) : T (n + 1) = reach F (T n) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone T := tower_mono _
  have union {v} : v ∈ ⨆ n, T n ↔ ∃ n, v ∈ T n := Submodule.mem_iSup_of_directed T mono.directed_le
  refine union.1 (h.generates _ (le_iSup T 0) (sup_le le_rfl (spanOf_le.2 ?_)) v)
  -- The words of a vertex in the union lie in one of its members, and then its cycle lies in the next.
  rintro _ ⟨Z, ⟨i, hi, vertex⟩, j, rfl⟩ p
  have := net.bounds
  obtain ⟨a, mask⟩ := union.1 vertex.mask
  obtain ⟨b, first⟩ := union.1 (vertex.x i le_rfl (by omega))
  obtain ⟨c, last⟩ := union.1 (vertex.x (i + net.d - 1) (by omega) (by omega))
  have hZ : Z.Touches (T (a + b + c)) := by
    refine ⟨i, hi, mono (by omega) mask, fun k _ _ => ?_⟩
    obtain rfl | rfl : k = i ∨ k = i + net.d - 1 := by omega
    exacts [mono (by omega) first, mono (by omega) last]
  exact union.2 ⟨a + b + c + 1, succ _ ▸ hZ.in_reach.round j p⟩

theorem Presents.exists_le_tower (h : A.Presents F) (fg : U.FG) : ∃ n, U ≤ (reach F)^[n] A.space := by
  choose level mem using h.exists_mem_tower
  obtain ⟨s, rfl⟩ := fg
  exact ⟨s.sup level, Submodule.span_le.2 fun v hv => tower_mono _ (Finset.le_sup hv) (mem v)⟩

/-- To prove something of a presentation, prove it once `U` is known, and carry it back down one extension at a time. -/
theorem Admissible.descend {P : Database net V → Prop} (h : A.Admissible F) (fg : U.FG)
    (top : ∀ B : Database net V, B.Admissible F → U ≤ B.space → P B)
    (down : ∀ B : Database net V, B.Admissible F → P (B.extend F) → P B) : P A := by
  obtain ⟨n, le⟩ := h.exists_le_tower fg
  induction n generalizing A with
  | zero => exact top A h le
  | succ n ih => exact down A h (ih h.admissible_extend le)

/-! ## Closed presentations are tame -/

/-- The entries of `Z` in the database all lie on the arc. -/
structure Within (A : Database net V) (Z : Cycle F) (α : Arc net) : Prop where
  round : ∀ j : Fin net.r, Z.round j ∈ A.rounds → α.HasRound j
  cipher : Z.cipher ∈ A.ciphers → α.Wraps

/-- The database holds all the entries of `Z`. -/
structure Complete (A : Database net V) (Z : Cycle F) : Prop where
  rounds : Z ∈ cycles F A.rounds
  cipher : Z.cipher ∈ A.ciphers

/-- The cycle is complete, or has all its entries of the database on an arc with at most five rounds (for Even–Mansour,
four). -/
def TameAt (A : Database net V) (Z : Cycle F) : Prop := A.Complete Z ∨ ∃ α : Arc net, α.Short (net.d + 3) ∧ A.Within Z α

/-- This holds for all cycles, also for those with no known vertex. -/
def Tame (A : Database net V) (F : Oracle net.roundShape V) : Prop := ∀ Z : Cycle F, A.TameAt Z

theorem Closed.complete_or_short (h : A.Closed F) (hZ : Z.Touches A.space) :
    A.Complete Z ∨ (A.chain Z).Short (net.d + 1) := by
  by_cases window : Z.HasWindow A.rounds
  · exact .inl ⟨h.saturated Z window, h.cipher Z (h.saturated Z window)⟩
  · exact .inr (Arc.short_of_no_window (h.isChain hZ).round window)

theorem Closed.tameAt_of_touches (h : A.Closed F) (hZ : Z.Touches A.space) : A.TameAt Z := by
  have := net.bounds
  refine (h.complete_or_short hZ).imp_right fun short => ⟨A.chain Z, by omega, fun j => (h.round_mem_iff hZ).1, ?_⟩
  intro cipher
  have := (h.isChain hZ).cipher cipher
  omega

/-- Any cycle gets a known vertex somewhere in the tower, and further down it has only fewer entries. -/
theorem Closed.tame (h : A.Closed F) : A.Tame F := by
  intro Z
  refine h.descend (P := fun B => B.Closed F → B.TameAt Z) (spanOf_fg (Set.finite_singleton Z.cipher)) ?_ ?_ h
  · intro B _ known closed
    exact closed.tameAt_of_touches (Cycle.touches_of_cipher_point ((spanOf_le.1 known _ rfl).point false))
  · intro B hB above closed
    obtain complete | ⟨α, short, within⟩ := above hB.closed_extend
    · exact closed.tameAt_of_touches (cipher_mem_extend.1 complete.cipher)
    · exact .inr ⟨α, short, fun j mem => within.round j (hB.rounds_subset_extend mem),
        fun mem => within.cipher (hB.ciphers_subset_extend mem)⟩

end Database
end QuantumIdealCipher
