import QuantumIdealCipher.Chains.Descent

/-! # Removing entries from a presentation

A useless entry only defines its answer, and the part of a cycle off a supporting arc only defines its free coordinates.
So they can be removed from a presentation, together with the words that they define. For a group these would be Tietze
transformations. This takes the place of Lemma 11.6 (a), apart from admissibility, which is in `Stripping`.

The words that stay are those on which the witnesses vanish. A substitution that makes the remaining entries true can be
changed at will on the removed words, and we change it so that it makes the removed entries true as well. -/

noncomputable section
namespace QuantumIdealCipher
open LinearMap
variable {net : Network} {V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']
  {F : Oracle net.roundShape V} {A B : Database net V} {Z : Cycle F} {α : Arc net} {K U W : Submodule F2 V} {σ : Shape}

/-! ## Splitting off words that have witnesses -/

section Splitting
variable {ι : Type} {f : ι → V →ₗ[F2] F2} {v : ι → V}

/-- The part of `W` on which all the functionals vanish. -/
def commonKernel (W : Submodule F2 V) (f : ι → V →ₗ[F2] F2) : Submodule F2 V := W ⊓ ker (LinearMap.pi f)

theorem mem_commonKernel {u : V} (mem : u ∈ W) (zero : ∀ i, f i u = 0) : u ∈ commonKernel W f := ⟨mem, funext zero⟩

theorem le_commonKernel (le : K ≤ W) (zero : ∀ i, K ≤ ker (f i)) : K ≤ commonKernel W f :=
  fun _ hu => mem_commonKernel (le hu) fun i => zero i hu

theorem Entry.in_commonKernel {e : Entry σ V} (h : e.In W) (zero : ∀ i, e.In (ker (f i))) : e.In (commonKernel W f) :=
  fun p => mem_commonKernel (h p) fun i => zero i p

variable [Fintype ι] [DecidableEq ι]

/-- Together with words that are dual to the functionals, their common kernel spans all of `W`. -/
theorem le_of_commonKernel_le (dual : ∀ i j, f i (v j) = if j = i then 1 else 0) (inW : ∀ i, v i ∈ W)
    (le : commonKernel W f ≤ U) (inU : ∀ i, v i ∈ U) : W ≤ U := by
  intro u hu
  have rest : u + combine v (f · u) ∈ commonKernel W f :=
    mem_commonKernel (W.add_mem hu (combine_mem v inW _)) fun i => by simp [combine_eq_sum, dual, ZModModule.add_self]
  exact (U.add_mem_iff_left (combine_mem v inU _)).1 (le rest)

/-- A substitution can be given any values on these words, with no change on the common kernel. -/
theorem exists_substitution (dual : ∀ i j, f i (v j) = if j = i then 1 else 0) (W : Submodule F2 V) (φ : V →ₗ[F2] V')
    (value : ι → V') : ∃ φ' : V →ₗ[F2] V', (∀ u ∈ commonKernel W f, φ' u = φ u) ∧ ∀ i, φ' (v i) = value i := by
  refine ⟨φ + ∑ i, (f i).smulRight (value i - φ (v i)), fun u hu => ?_, fun i => ?_⟩
  · have zero : ∀ i, f i u = 0 := congrFun (mem_ker.1 hu.2)
    simp [LinearMap.sum_apply, zero]
  · simp [LinearMap.sum_apply, dual]

end Splitting

/-! ## The general rule -/

/-- Part of a presentation is a presentation, if the other words can be computed from it and the other entries can
always be made true by choosing these words. -/
theorem Database.Presents.shrink (h : A.Presents F) (sub : B.Sub A) (rounds_in : ∀ w ∈ B.rounds, w.In B.space)
    (ciphers_in : ∀ e ∈ B.ciphers, e.In B.space) (computable : A.space ≤ reach F B.space)
    (solve : ∀ (V' : Type) [AddCommGroup V'] [Module F2 V'] (F' : Oracle net.roundShape V') (φ : V →ₗ[F2] V'),
      B.TrueOf F' φ → ∃ φ' : V →ₗ[F2] V', (∀ v ∈ B.space, φ' v = φ v) ∧
        (Database.mk A.space (A.rounds \ B.rounds) (A.ciphers \ B.ciphers)).TrueOf F' φ') :
    B.Presents F where
  fg := h.fg.of_le sub.space
  rounds_mem := sub.rounds.trans h.rounds_mem
  rounds_in := rounds_in
  ciphers_mem := sub.ciphers.trans h.ciphers_mem
  ciphers_in := ciphers_in
  generates U le closed := h.generates U (computable.trans ((reach_mono le).trans closed)) closed
  universal V' _ _ F' φ holds := by
    obtain ⟨φ', same, removed⟩ := solve V' F' φ holds
    have unchanged {σ : Shape} {e : Entry σ V} (inside : e.In B.space) : e.map φ = e.map φ' :=
      Entry.ext rfl (funext fun p => (same _ (inside p)).symm)
    have holds' : A.TrueOf F' φ' := by
      refine ⟨fun w hw => ?_, fun e he => ?_⟩
      · by_cases kept : w ∈ B.rounds
        exacts [unchanged (rounds_in w kept) ▸ holds.rounds w kept, removed.rounds w ⟨hw, kept⟩]
      · by_cases kept : e ∈ B.ciphers
        exacts [unchanged (ciphers_in e kept) ▸ holds.ciphers e kept, removed.ciphers e ⟨he, kept⟩]
    obtain ⟨ψ, agree, all⟩ := h.universal V' F' φ' holds'
    exact ⟨ψ, fun v hv => (agree v (sub.space hv)).trans (same v hv), all⟩

/-! ## Removing a useless entry -/

/-- `W` arises from `U` by adjoining the answer of `e`, as new variables. -/
structure Entry.Defines (e : Entry σ V) (U W : Submodule F2 V) : Prop where
  le : U ≤ W
  point : ∃ back, (e.point back).In U
  spans : ∀ U', U ≤ U' → e.In U' → W ≤ U'
  /-- These variables can be chosen so that the entry is true of any given oracle. -/
  solve : ∀ (V' : Type) [AddCommGroup V'] [Module F2 V'] (φ : V →ₗ[F2] V') (O : Oracle σ V'),
    ∃ φ' : V →ₗ[F2] V', (∀ u ∈ U, φ' u = φ u) ∧ e.map φ' ∈ O.entries

/-- A useless entry only defines its answer. -/
theorem Useless.exists_defines {X : Set (Entry σ V)} {e : Entry σ V} (h : Useless K X e) (he : e ∈ X) (hK : K ≤ W)
    (inside : ∀ e ∈ X, e.In W) : ∃ U, K ≤ U ∧ (∀ e' ∈ X \ {e}, e'.In U) ∧ e.Defines U W := by
  obtain ⟨back, free⟩ := h
  choose f known one zero using free
  have dual (l l') : f l (e.answer back l') = if l' = l then 1 else 0 := by
    split_ifs with same
    · exact same ▸ one l'
    · exact zero l e he _ fun h => same (σ.answered_injective _ (congrArg Prod.snd h))
  have others (e') (he' : e' ∈ X \ {e}) : e'.In (commonKernel W f) :=
    Entry.in_commonKernel (inside e' he'.1) fun l p => zero l e' he'.1 p fun h => he'.2 (congrArg Prod.fst h)
  have point : (e.point back).In (commonKernel W f) := fun i =>
    mem_commonKernel (inside e he _) fun l => zero l e he _ fun h => σ.asked_ne_answered _ _ _ (congrArg Prod.snd h)
  refine ⟨commonKernel W f, le_commonKernel hK known, others, {
    le := inf_le_left
    point := ⟨back, point⟩
    spans U' le h := le_of_commonKernel_le dual (fun l => inside e he _) le fun l => h _
    solve V' _ _ φ O := ?_ }⟩
  obtain ⟨φ', same, answer⟩ := exists_substitution dual W φ (O.answer ((e.point back).map φ))
  have unmoved : (e.point back).map φ = (e.map φ').point back :=
    Point.ext rfl rfl (funext fun i => (same _ (point i)).symm)
  rw [unmoved] at answer
  exact ⟨φ', same, (e.map φ').point back, (congrArg _ (funext answer).symm).trans ((e.map φ').point_entry back)⟩

namespace Database

theorem Presents.remove_round (h : A.Presents F) (hK : K ≤ A.space) {w : net.Round V} (hw : w ∈ A.rounds)
    (useless : Useless (K ⊔ spanOf A.ciphers) A.rounds w) :
    ∃ U, K ≤ U ∧ (Database.mk U (A.rounds \ {w}) A.ciphers).Presents F := by
  obtain ⟨U, known, others, defines⟩ := useless.exists_defines hw (sup_le hK (spanOf_le.2 h.ciphers_in)) h.rounds_in
  obtain ⟨back, point⟩ := defines.point
  have computable : A.space ≤ reach F U := defines.spans _ le_reach (in_reach_of_point (h.rounds_mem hw) point)
  refine ⟨U, le_sup_left.trans known, ?_⟩
  refine h.shrink ⟨defines.le, fun _ h => h.1, subset_rfl⟩ others (spanOf_le.1 (le_sup_right.trans known)) computable ?_
  intro V' _ _ F' φ _
  obtain ⟨φ', same, solved⟩ := defines.solve V' φ F'
  refine ⟨φ', same, fun w' ⟨hw', gone⟩ => ?_, fun _ ⟨he, gone⟩ => (gone he).elim⟩
  rwa [show w' = w from by_contra fun other => gone ⟨hw', other⟩]

theorem Presents.remove_cipher (h : A.Presents F) (hK : K ≤ A.space) {e : net.Cipher V} (he : e ∈ A.ciphers)
    (useless : Useless (K ⊔ spanOf A.rounds) A.ciphers e) :
    ∃ U, K ≤ U ∧ (Database.mk U A.rounds (A.ciphers \ {e})).Presents F := by
  obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.ciphers_mem he)
  obtain ⟨U, known, others, defines⟩ := useless.exists_defines he (sup_le hK (spanOf_le.2 h.rounds_in)) h.ciphers_in
  obtain ⟨back, point⟩ := defines.point
  have computable : A.space ≤ reach F U :=
    defines.spans _ le_reach (Cycle.touches_of_cipher_point point).in_reach.cipher
  refine ⟨U, le_sup_left.trans known, ?_⟩
  refine h.shrink ⟨defines.le, subset_rfl, fun _ h => h.1⟩ (spanOf_le.1 (le_sup_right.trans known)) others computable ?_
  intro V' _ _ F' φ _
  obtain ⟨φ', same, solved⟩ := defines.solve V' φ F'.cipher
  refine ⟨φ', same, fun _ ⟨hw, gone⟩ => (gone hw).elim, fun e ⟨he, gone⟩ => ?_⟩
  rwa [show e = Z.cipher from by_contra fun other => gone ⟨he, other⟩]

/-- Cipher entries on complete cycles follow from the round entries. -/
theorem Presents.drop_ciphers (h : A.Presents F) (real : A.Real F) : (Database.mk A.space A.rounds ∅).Presents F := by
  refine h.shrink ⟨le_rfl, subset_rfl, Set.empty_subset _⟩ h.rounds_in (fun _ he => he.elim) le_reach ?_
  refine fun V' _ _ F' φ holds => ⟨φ, fun _ _ => rfl, fun _ ⟨hw, gone⟩ => (gone hw).elim, fun e ⟨he, _⟩ => ?_⟩
  obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.ciphers_mem he)
  exact Trace.map_cipher_mem fun j => holds.rounds _ (real Z he j)

end Database

/-! ## Cutting a cycle back -/

/-- An arc whose entries are true is part of an encryption. -/
theorem Trace.exists_cycle_along (t : Trace net V) (rounds : ∀ j : Fin net.r, α.HasRound j → t.round j ∈ F.entries)
    (cipher : α.Wraps → t.cipher ∈ F.cipher.entries) :
    ∃ Y : Cycle F, Y.AgreeAt t α.first ∧ ∀ c < net.r + net.d, α.Has c → Y.x c = t.x c := by
  have := net.bounds
  obtain ⟨Y, start⟩ := Cycle.exists_agreeAt F t (level := α.first) (by omega)
  have walk {s} (agree : Y.AgreeAt t s) (i) (onArc : s ≤ i ∧ i ≤ net.r ∧ ∀ j, s ≤ j → j < i → α.HasRound j) :
      Y.AgreeAt t i := by
    obtain ⟨le, hi, has⟩ := onArc
    refine (along_rounds hi (fun j low high => ?_) le le_rfl).2 agree
    exact agreeAt_succ_iff_of_mem (Y.round_mem j) (rounds j (has j low high))
  refine ⟨Y, start, ?_⟩
  rintro c lt (straight | ⟨wraps, beforeCipher | afterCipher⟩)
  · exact (walk start (max α.first (min c α.last)) ⟨by omega, by omega, by omega⟩).x c (by omega) (by omega)
  · exact (walk start (min c net.r) ⟨by omega, by omega, by omega⟩).x c (by omega) (by omega)
  · have ciphertext : Y.AgreeAt t net.r := walk start net.r ⟨by omega, le_rfl, by omega⟩
    have point : Y.cipher.point true = t.cipher.point true := cipher_point_eq_iff.2 ciphertext
    have same : Y.cipher = t.cipher := Oracle.eq_of_same_point Y.cipher_mem (cipher wraps) point
    have plaintext : Y.AgreeAt t 0 := (cipher_eq_iff.1 same).1
    exact (walk plaintext (min c α.last) ⟨by omega, by omega, by omega⟩).x c (by omega) (by omega)

namespace Database

/-- The database without the entries of `Z` off the arc, and with the space `U`. -/
@[reducible] def cutBack (A : Database net V) (Z : Cycle F) (α : Arc net) (U : Submodule F2 V) : Database net V where
  space := U
  rounds := {w ∈ A.rounds | ∀ j : Fin net.r, Z.round j = w → α.HasRound j}
  ciphers := {e ∈ A.ciphers | Z.cipher = e → α.Wraps}

/-- A witness for a coordinate off the arc vanishes on all that is left. -/
theorem Witness.cutBack_in_ker {c : ℕ} {f : V →ₗ[F2] F2} (h : (A.withSpace K).Witness Z c f) (off : ¬ α.Has c) :
    (∀ w ∈ (A.cutBack Z α U).rounds, w.In (ker f)) ∧ ∀ e ∈ (A.cutBack Z α U).ciphers, e.In (ker f) := by
  refine ⟨fun w ⟨hw, onArc⟩ => h.round_in_of hw fun j same => ?_, fun e ⟨he, onArc⟩ => h.cipher_in_of he fun same => ?_⟩
  · have := onArc j same
    omega
  · have := onArc same
    omega

/-- A substitution that takes `Z` to an encryption makes all the entries true that are cut away. -/
theorem trueOf_cut_away {F' : Oracle net.roundShape V'} {φ : V →ₗ[F2] V'} (Y : Cycle F')
    (agree : ∀ i ≤ net.r, Y.AgreeAt (Z.map φ) i) :
    (Database.mk W (A.rounds \ (A.cutBack Z α U).rounds) (A.ciphers \ (A.cutBack Z α U).ciphers)).TrueOf F' φ := by
  have rounds (j : Fin net.r) : (Z.round j).map φ ∈ F'.entries := by
    rw [Trace.map_round, ← Trace.round_congr (agree _ j.2.le) (agree _ j.2)]
    exact Y.round_mem j
  refine ⟨fun w ⟨hw, gone⟩ => ?_, fun e ⟨he, gone⟩ => ?_⟩ <;> by_contra wrong
  · exact gone ⟨hw, fun j same => (wrong (same ▸ rounds j)).elim⟩
  · exact gone ⟨he, fun same => (wrong (same ▸ Trace.map_cipher_mem rounds)).elim⟩

/-- A complete cycle can be cut back to a supporting arc. -/
theorem Presents.cut (h : A.Presents F) (hK : K ≤ A.space) (complete : A.Complete Z)
    (supports : (A.withSpace K).Supports Z α) : ∃ U, K ≤ U ∧ (A.cutBack Z α U).Presents F := by
  have := net.bounds
  have known : Z.In A.space := Cycle.in_of_rounds fun j => h.rounds_in _ (complete.rounds j)
  choose f witness using fun c : {c : Fin (net.r + net.d) // ¬ α.Has c} => supports c c.1.2 c.2
  have dual (c c') : f c (Z.x (c' : {c : Fin (net.r + net.d) // ¬ α.Has c})) = if c' = c then 1 else 0 :=
    ((witness c).x c').trans (if_congr (by simp [Subtype.ext_iff, Fin.ext_iff]) rfl rfl)
  -- The free coordinates go, and the arc stays.
  let U := commonKernel A.space f
  have mask : Z.mask ∈ U := mem_commonKernel known.mask fun c => (witness c).mask
  have onArc {c} (has : α.Has c) : Z.x c ∈ U :=
    mem_commonKernel (known.x c) fun c' => (witness c').zero c fun same => c'.2 (same ▸ has)
  have hZ : Z.Touches U := ⟨α.first, by omega, mask, fun c _ _ => onArc (by omega)⟩
  have vanish (c) := (witness c).cutBack_in_ker (U := U) c.2
  refine ⟨U, le_commonKernel hK fun c => (witness c).space, h.shrink ⟨inf_le_left, fun _ h => h.1, fun _ h => h.1⟩
    (fun w hw => Entry.in_commonKernel (h.rounds_in w hw.1) fun c => (vanish c).1 w hw)
    (fun e he => Entry.in_commonKernel (h.ciphers_in e he.1) fun c => (vanish c).2 e he)
    (le_of_commonKernel_le dual (fun _ => known.x _) le_reach fun _ => hZ.in_reach.x _) ?_⟩
  -- Under other round functions the arc lies on a cycle `Y`. Its coordinates are substituted for the free ones.
  intro V' _ _ F' φ holds
  obtain ⟨Y, start, along⟩ := (Z.map φ).exists_cycle_along (F := F') (α := α)
    (fun j has => Z.map_round φ j ▸ holds.rounds _ ⟨complete.rounds j, fun _ same => Cycle.position_eq same ▸ has⟩)
    (fun wraps => Z.map_cipher φ ▸ holds.ciphers _ ⟨complete.cipher, fun _ => wraps⟩)
  obtain ⟨φ', same, free⟩ := exists_substitution dual A.space φ fun c => Y.x c
  refine ⟨φ', same, trueOf_cut_away Y fun i _ => ⟨start.key, fun d => (start.mask d).trans (same _ mask).symm, ?_⟩⟩
  intro c _ _
  by_cases has : α.Has c
  · exact (along c (by omega) has).trans (same _ (onArc has)).symm
  · exact (free ⟨⟨c, by omega⟩, has⟩).symm

end Database
end QuantumIdealCipher
