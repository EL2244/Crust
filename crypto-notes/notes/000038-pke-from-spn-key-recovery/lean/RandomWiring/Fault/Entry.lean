import RandomWiring.Fault.Geometry
import RandomWiring.Network.Locality

/-!
# Feeding a guess to the entry port

The nodes below the entry port form a tree that the fault does not touch. The target is one of its leaves. By setting a
second leaf, the attacker arranges that the word at the entry port is zero if and only if the target has a guessed
value.
-/

noncomputable section
namespace RandomWiring.Gadget

variable {F : Type} [Words F] {a h H n : ℕ} {route : Route a}

/-! ## The tree below the entry port -/

section
variable {W : Wiring a h} (G : Gadget W route H) {e e' : Position a h}

/-- The input `e` is the entry port or lies below it, and it reads a wire `n` levels above the bottom of the window. -/
structure BelowEntry (n : ℕ) (e : Position a h) : Prop where
  mem : e.1 ∈ G.nodes
  outward : G.Outward e.1 (.inl e.2)
  not_main : ¬G.Main e.1 (.inl e.2)
  round : G.round e.1 = n + 1
  dist : G.dist e.1 + n = (H - 1) / 2

theorem belowEntry_entry : G.BelowEntry ((H - 1) / 2) G.path.entry := by
  obtain ⟨mem, zero, round⟩ : G.path.entry.1 ∈ G.nodes ∧ G.dist G.path.entry.1 = 0 ∧
    G.round G.path.entry.1 = (H + 1) / 2 + 0 := G.on_path 0 0 (Nat.zero_le _)
  refine ⟨mem, ⟨?_, by omega⟩, fun main => (main_inl zero).1 main rfl, by have := G.eight_le; omega, by omega⟩
  rintro ⟨p, k, lt, ⟨-, ⟨⟩⟩ | ⟨same, -⟩⟩
  exact k.succ_ne_zero ((G.path.column_eq_iff 0 p 0 _ (Nat.zero_le _) lt).1 same).1.symm

variable {G}

theorem BelowEntry.step (below : G.BelowEntry (n + 1) e) :
    G.parent (W e).1 = .inr (W e).2 ∧ ∀ j, G.BelowEntry n ((W e).1, j) := by
  obtain ⟨mem, outward, not_main, round, dist⟩ := below
  have child : G.Child e.1 (.inl e.2) (W e).1 (.inr (W e).2) :=
    child mem (by omega) outward (by simp only [nextRound, Sum.elim_inl]; omega) rfl
  have round' : G.round (W e).1 = G.round e.1 - 1 := child.round
  exact ⟨child.parent, fun j => ⟨child.mem', child.outward' Sum.inl_ne_inr, mt (child.main_iff _).1 not_main,
    by dsimp only; omega, by have := child.dist; dsimp only; omega⟩⟩

/-- The paths down from such inputs never meet. -/
theorem BelowEntry.down_injective (below : G.BelowEntry n e) (below' : G.BelowEntry n e') {ω ω' : List (Fin a)}
    (length : ω.length = n) (length' : ω'.length = n) (meet : W.down (W e) ω = W.down (W e') ω') : e = e' ∧ ω = ω' := by
  induction n generalizing e e' ω ω' with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 length
    obtain rfl := List.length_eq_zero_iff.1 length'
    exact ⟨W.injective meet, rfl⟩
  | succ n ih =>
    obtain ⟨j, ω, rfl⟩ := List.exists_cons_of_length_eq_add_one length
    obtain ⟨j', ω', rfl⟩ := List.exists_cons_of_length_eq_add_one length'
    obtain ⟨same, rfl⟩ := ih (below.step.2 j) (below'.step.2 j') (Nat.succ.inj length) (Nat.succ.inj length') meet
    obtain ⟨column, rfl⟩ := Prod.mk.inj same
    have output := below.step.1.symm.trans ((congrArg G.parent column).trans below'.step.1)
    exact ⟨W.injective (Prod.ext column (Sum.inr.inj output)), rfl⟩

theorem BelowEntry.onePath (below : G.BelowEntry n e) {ω : List (Fin a)} (length : ω.length = n) :
    W.OnePath n (W.down (W e) ω) (W e) :=
  ⟨ω, ⟨length, rfl⟩, fun _ path => (below.down_injective below path.1 length path.2).2⟩

theorem BelowEntry.exists_leaf (below : G.BelowEntry n e) {ω : List (Fin a)} (length : ω.length = n) :
    ∃ e', G.BelowEntry 0 e' ∧ W.down (W e) ω = W e' := by
  subst length
  induction ω generalizing e with
  | nil => exact ⟨e, below, rfl⟩
  | cons j ω ih => exact ih (below.step.2 j)

theorem BelowEntry.not_active (below : G.BelowEntry 0 e) : ¬G.Active e.1 :=
  fun active => below.not_main (active.main (by have := below.dist; have := G.eight_le; omega) _)

theorem mem_bottom_of_round (mem : e.1 ∈ G.nodes) (round : G.round e.1 = 1) : W e ∈ G.bottom.wires :=
  Finset.mem_image_of_mem _ (by simp [mem, round])

variable (G)

theorem target_eq_down : G.bottom.target = W.down (W G.path.entry) (.replicate ((H - 1) / 2) G.path.first) := by
  show W.down _ (.replicate ((H + 1) / 2) _) = _
  rw [show (H + 1) / 2 = (H - 1) / 2 + 1 by have := G.eight_le; omega]
  rfl

theorem not_active_target : ¬G.Active (W.symm G.bottom.target).1 := by
  obtain ⟨e, below, leaf⟩ := G.belowEntry_entry.exists_leaf (List.length_replicate (a := G.path.first))
  rw [G.target_eq_down, leaf, Equiv.symm_apply_apply]
  exact below.not_active

/-- The key words of the wires that the gadget writes within its window, if this begins after level `ℓ`. -/
def keys (ℓ : ℕ) (κ : RoundKeys F a h) (v : Position a h) : F :=
  if v.1 ∈ G.nodes ∧ G.round v.1 < H then κ (ℓ + G.round v.1) v else 0

theorem keys_apply {v : Position a h} (mem : v.1 ∈ G.nodes) (round : G.round v.1 = n + 1) (inside : n + 1 < H) (ℓ : ℕ)
    (κ : RoundKeys F a h) : G.keys ℓ κ v = κ (ℓ + n + 1) v := by
  rw [keys, round, ite_eq_left ⟨mem, inside⟩]
  rfl

end

/-! ## The word at the entry port -/

variable {N : Network F a h} (G : Gadget N.W route H) {ℓ : ℕ} {κ κ' : RoundKeys F a h} {s s' : State F a h}

/-- The word `u` at the entry port, if the state at the bottom of the window is `s`. -/
def entryWord (ℓ : ℕ) (κ : RoundKeys F a h) (s : State F a h) : F :=
  N.S (N.rounds κ ℓ ((H - 1) / 2) s (N.W G.path.entry))

theorem entryWord_congr (keys : G.keys ℓ κ = G.keys ℓ κ') (leaves : ∀ e, G.BelowEntry 0 e → s (N.W e) = s' (N.W e)) :
    G.entryWord ℓ κ s = G.entryWord ℓ κ' s' := by
  suffices ∀ n e, G.BelowEntry n e → N.rounds κ ℓ n s (N.W e) = N.rounds κ' ℓ n s' (N.W e) from
    congrArg N.S (this _ _ G.belowEntry_entry)
  intro n
  induction n with
  | zero => exact leaves
  | succ n ih =>
    intro e below
    have next := below.step.2 e.2
    have key := G.keys_apply (F := F) (v := N.W e) next.mem next.round (by have := below.dist; omega) ℓ
    have inputs (j) := ih _ (below.step.2 j)
    simp only [Network.rounds_succ_apply, inputs]
    rw [← key κ, ← key κ', keys]

/-- **Equation (11.2).** For each guess `b`, the leaves other than the target can be set so that `u = 0` if and only if
the guess is right. -/
theorem exists_guess (mds : IsMDS N.M) (ℓ : ℕ) (κ₀ : RoundKeys F a h) (b : F) :
    ∃ side : State F a h, ∀ κ, G.keys ℓ κ = G.keys ℓ κ₀ → ∀ s : State F a h,
      (∀ v ∈ G.bottom.sides, ¬G.Active (N.W.symm v).1 → s v = side v) →
      (G.entryWord ℓ κ s = 0 ↔ b = s G.bottom.target) := by
  have below := G.belowEntry_entry
  have target := below.onePath (List.length_replicate (a := G.path.first))
  rw [← G.target_eq_down] at target
  obtain ⟨τ', other, one⟩ : ∃ τ', G.bottom.target ≠ τ' ∧ N.W.OnePath ((H - 1) / 2) τ' (N.W G.path.entry) := by
    refine ⟨_, fun same => ?_, below.onePath (List.length_replicate (a := G.path.output 1 0))⟩
    rw [G.target_eq_down] at same
    have paths := (below.down_injective below List.length_replicate List.length_replicate same).2
    have ports := (List.replicate_inj.1 paths).2.resolve_left (by have := G.eight_le; omega)
    simp [DoublePath.first, Fin.ext_iff, G.path.output_source] at ports
  obtain ⟨δ, zero⟩ := (Network.bijective_of_onePath mds one κ₀ ℓ (Pi.single G.bottom.target b)).2 (N.S.symm 0)
  refine ⟨Pi.single τ' δ, fun κ keys s sides => ?_⟩
  have word : G.entryWord ℓ κ s =
      G.entryWord ℓ κ₀ (Pi.single τ' δ + Pi.single G.bottom.target (s G.bottom.target)) := by
    refine G.entryWord_congr keys fun e leaf => ?_
    by_cases is_target : N.W e = G.bottom.target
    · simp [is_target, other]
    · rw [sides _ (Finset.mem_erase.2 ⟨is_target, mem_bottom_of_round leaf.mem leaf.round⟩)
        (by simpa using leaf.not_active), Pi.add_apply, Pi.single_eq_of_ne is_target, add_zero]
  have right : N.rounds κ₀ ℓ ((H - 1) / 2) (Pi.single τ' δ + Pi.single G.bottom.target b) (N.W G.path.entry) =
      N.S.symm 0 :=
    (congrArg (fun s : State F a h => N.rounds κ₀ ℓ ((H - 1) / 2) s (N.W G.path.entry)) (add_comm _ _)).trans zero
  rw [word, entryWord, ← Equiv.eq_symm_apply, ← right, eq_comm]
  exact (Network.bijective_of_onePath mds target κ₀ ℓ (Pi.single τ' δ)).1.eq_iff

end RandomWiring.Gadget
