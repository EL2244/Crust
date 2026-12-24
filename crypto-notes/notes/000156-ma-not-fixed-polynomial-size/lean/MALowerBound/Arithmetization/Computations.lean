import MALowerBound.Arithmetization.Formulas
import MALowerBound.Arithmetization.Squaring

/-!
# From a computation to a family of polynomials

A computation in which each bit of the next configuration is given by a formula is decided by a family. The transition
matrix is arithmetized and then squared `l` times, where `l` is the number of bits of a configuration.

The paper assumes that there is only one accepting configuration. We arrange this by sending every accepting
configuration to the string of ones.
-/

noncomputable section

namespace MALowerBound

open Complexity Squaring Classical

/-- A walk in a finite set that ever reaches a fixed point is there after as many steps as the set has elements. -/
theorem iterate_card_eq_of_fixed {X : Type} [Fintype X] {f : X → X} {x z : X} (fixed : f z = z) {t : ℕ}
    (h : f^[t] x = z) : f^[Fintype.card X] x = z := by
  induction t using Nat.strongRecOn with | ind t ih =>
  by_cases short : t ≤ Fintype.card X
  · rw [← Nat.sub_add_cancel short, Function.iterate_add_apply, h, Function.iterate_fixed fixed]
  -- A longer walk has a loop, which we cut out.
  have cut (i j : Fin t) (lt : i.val < j) (same : f^[i] x = f^[j] x) := ih (t - j + i) (by omega) <| by
    rw [Function.iterate_add_apply, same, ← Function.iterate_add_apply, Nat.sub_add_cancel j.2.le, h]
  obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin t => f^[i] x) (by simpa using short)
  obtain lt | lt := lt_or_gt_of_ne ne
  exacts [cut i j lt same, cut j i lt same.symm]

/-- A computation that accepts the language `H`. Its configurations consist of bits with names in `V`. -/
structure Computation (W : World) (H : Lang) (V : Type) [Coded V] where
  /-- The bits that are in use on inputs of length `m`. -/
  bits : ℕ → List V
  /-- The configuration on the input `x` after `t` steps. -/
  run {m : ℕ} (x : Fin m → Bool) (t : ℕ) : V → Bool
  /-- Each bit of the first configuration is a bit of the input or a constant. -/
  start : ∀ m, V → Fin m ⊕ Bool
  /-- The formula for each bit of the next configuration. -/
  Next : ℕ → V → (V → Bool) → Prop
  /-- A configuration accepts if all of these bits are set. -/
  flags : Finset V
  flags_subset : ∀ m, ∀ v ∈ flags, v ∈ bits m
  run_zero : ∀ m x v, run x 0 v = (start m v).elim x id
  run_succ : ∀ m (x : Fin m → Bool) t ξ, (∀ v ∈ bits m, ξ v = run x t v) → ∀ v ∈ bits m, Next m v ξ ↔ run x (t + 1) v
  mem_iff : ∀ m (x : Fin m → Bool), List.ofFn x ∈ H ↔ ∃ t, ∀ v ∈ flags, run x t v
  fast_bits : PTime enc bits
  fast_start : PTime (ext enc fun _ => V) fun p => start p.1 p.2
  arithmetized : Arithmetized W enc fun p : ℕ × V => Next p.1 p.2

namespace Computation

variable {W : World} {H : Lang} {V : Type} [Coded V] (C : Computation W H V) {m : ℕ}

/-! ## Configurations as strings -/

/-- A configuration, as the string of the bits in use. -/
abbrev State (m : ℕ) : Type := Fin (C.bits m).length → Bool

/-- The bit of a string that has the name `v`. -/
def read (ξ : C.State m) (v : V) : Bool := if h : (C.bits m).idxOf v < (C.bits m).length then ξ ⟨_, h⟩ else false

/-- The next string. After an accepting one come only ones. -/
def next (ξ : C.State m) : C.State m := fun i => (∀ v ∈ C.flags, C.read ξ v) ∨ C.Next m ((C.bits m).get i) (C.read ξ)

/-- The string after `t` steps of the computation. -/
def state (x : Fin m → Bool) (t : ℕ) : C.State m := fun i => C.run x t ((C.bits m).get i)

theorem read_eq (ξ : V → Bool) {v : V} (hv : v ∈ C.bits m) : C.read (fun i => ξ ((C.bits m).get i)) v = ξ v := by
  simp [read, List.idxOf_lt_length_of_mem hv]

theorem next_of_accepts (ξ : V → Bool) (h : ∀ v ∈ C.flags, ξ v) :
    C.next (fun i => ξ ((C.bits m).get i)) = fun _ => true :=
  funext fun _ => decide_eq_true (.inl fun v hv => (C.read_eq ξ (C.flags_subset m v hv)).trans (h v hv))

/-- Until the computation accepts, the map `next` follows it. -/
theorem iterate_next {x : Fin m → Bool} : ∀ {t : ℕ}, (∀ u < t, ¬∀ v ∈ C.flags, C.run x u v) →
    C.next^[t] (C.state x 0) = C.state x t
  | 0, _ => rfl
  | t + 1, h => funext fun i => by
    have read (v) (hv : v ∈ C.bits m) : C.read (C.state x t) v = C.run x t v := C.read_eq _ hv
    rw [Function.iterate_succ_apply', iterate_next fun u hu => h u (by omega), next, Bool.eq_iff_iff,
      decide_eq_true_iff, C.run_succ m x t _ read _ (List.get_mem ..)]
    exact or_iff_right fun k => h t (by omega) fun v hv => read v (C.flags_subset m v hv) ▸ k v hv

/-- The input is accepted if and only if `2 ^ l` steps lead to the string of ones. -/
theorem mem_iff_iterate (x : Fin m → Bool) :
    List.ofFn x ∈ H ↔ C.next^[2 ^ (C.bits m).length] (C.state x 0) = fun _ => true := by
  rw [C.mem_iff]
  refine ⟨fun h => ?_, fun h => by_contra fun never => never ⟨2 ^ (C.bits m).length, fun v hv => ?_⟩⟩
  · have reached : C.next^[Nat.find h + 1] (C.state x 0) = fun _ => true := by
      rw [Function.iterate_succ_apply', C.iterate_next fun _ => Nat.find_min h]
      exact C.next_of_accepts _ (Nat.find_spec h)
    simpa using iterate_card_eq_of_fixed (C.next_of_accepts (fun _ => true) fun _ _ => rfl) reached
  · obtain ⟨i, rfl⟩ := List.get_of_mem (C.flags_subset m v hv)
    rw [C.iterate_next fun u _ k => never ⟨u, k⟩] at h
    exact congrFun h i

/-! ## The family -/

/-- The successor relation is a formula in the bits `(false, i)` of one string and the bits `(true, i)` of the next. -/
theorem arithmetized_next : Arithmetized W enc fun m (ξ : Bool × ℕ → Bool) =>
    C.next (m := m) (fun i => ξ (false, i)) = fun i => ξ (true, i.val) := by
  have bits := C.fast_bits
  have formula : Arithmetized W enc fun (p : ℕ × V) ξ => (∀ v ∈ C.flags, ξ v) ∨ C.Next p.1 p.2 ξ :=
    .or (.forall_mem (.const _) (.var .var)) C.arithmetized
  have each := formula.subst (e' := ext enc fun m => Fin (C.bits m).length) (fun p => (p.1, (C.bits p.1).get p.2))
    (fun p v => if (C.bits p.1).idxOf v < (C.bits p.1).length then some (false, (C.bits p.1).idxOf v) else none)
    (PTime.pair (by polytime) (by polytime)) (by polytime)
  refine Arithmetized.congr (.all (by ptime) ?_) fun _ _ => funext_iff
  refine (each.iff (.var (v := fun p => (true, p.2.val)) (by ptime))).congr fun ⟨m, i⟩ ξ => ?_
  unfold next read
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [apply_ite (Option.elim · false ξ), Option.elim_some, Option.elim_none, dite_eq_ite]

/-- The polynomial `E_0`: the transition matrix has low degree and is easy to evaluate. -/
theorem exists_matrix : ∃ (E : ∀ m κ, (ξ ξ' : Fin (C.bits m).length → W.𝔽 κ) → W.𝔽 κ) (D : ℕ → ℕ),
    (∀ m κ, IsMatrixOf (E m κ) C.next ∧ HasBlockDegree (E m κ) (D m)) ∧ PTime enc D ∧
    ∀ {α : Type} {e : α → Tree} {m κ : α → ℕ} {ξ ξ' : ∀ a, Fin (C.bits (m a)).length → W.𝔽 (κ a)},
      PTime e m → PTime e κ → PBound e (fun a => 2 ^ κ a) → PTime e ξ → PTime e ξ' →
      PTimeWith W.O e fun a => E (m a) (κ a) (ξ a) (ξ' a) := by
  obtain ⟨g, D, agrees, degree, hD, easy⟩ := C.arithmetized_next
  let both {l : ℕ} {X : Type} (zero : X) (ξ ξ' : Fin l → X) (v : Bool × ℕ) : X :=
    if h : v.2 < l then if v.1 then ξ' ⟨v.2, h⟩ else ξ ⟨v.2, h⟩ else zero
  refine ⟨fun m κ ξ ξ' => g m κ (both 0 ξ ξ'), D, fun m κ => ⟨fun ξ ξ' => ?_, fun _ u v a b hu hv => ?_⟩, hD,
    fun {_ _ m κ _ _} hm hκ small _ _ => easy m κ _ hm hκ small ?_⟩
  · have boolean : both (0 : W.𝔽 κ) (cubePoint ξ) (cubePoint ξ') = cubePoint (both false ξ ξ') :=
      funext fun v => by simp only [both, cubePoint]; grind
    simp only [boolean, agrees]
    simp [both]
  · refine ((degree m κ).comp (e := a + b) fun name => ?_).mono (mul_add ..).le
    simp only [both, id]
    split_ifs
    exacts [(hv _).mono (by omega), (hu _).mono (by omega), .const 0]
  · have := C.fast_bits.pull m hm
    simp only [both]
    ptime

/-- **A computation is decided by a family**, with three variables for each bit of a configuration. -/
theorem exists_family :
    ∃ 𝓕 : Family W, 𝓕.Decides H ∧ ∀ m, 𝓕.M m = 3 * (C.bits m).length ∧ 𝓕.I m ≤ 𝓕.M m ^ 2 := by
  obtain ⟨E, D, matrix, hD, easy⟩ := C.exists_matrix
  have bits := C.fast_bits.polyTime
  let l (m : ℕ) := (C.bits m).length
  let 𝓕 : Family W :=
    { M m := l m + l m + l m
      I m := (l m + 1) * l m
      D m := 4 * D m
      f m κ := Squaring.sequence (E m κ)
      step m i := step (l m) (i % (l m + 1))
      f_succ _ _ i _ := sequence_succ i
      degree m κ _ _ := ((matrix m κ).2.iterate_square _).degree_stage _
      fast_M := by polytime
      fast_I := by polytime
      fast_D := by polytime
      fast_step := by polytime
      fast_first := by
        have hq := PTime.paddedBy_self (T := fun q : Σ m κ, Fin (l m + l m + l m) → W.𝔽 κ => 2 ^ q.2.1)
        have hp := hq.sigmaSnd.sigmaSnd
        simp only [Squaring.sequence, Nat.zero_div, Nat.zero_mod, Function.iterate_zero_apply, stage]
        exact easy hq.sigmaFst hq.sigmaSnd.sigmaFst (PTime.paddedBy_bound _).pbound (by polytime) (by polytime) }
  -- The last polynomial is evaluated at the first configuration and the string of ones.
  refine ⟨𝓕, ⟨fun m => join (fun i => C.start m ((C.bits m).get i)) (fun _ => .inr true) fun _ => .inr false, ?_,
    fun m κ x => ?_⟩, fun m => ⟨by simp only [𝓕, l]; omega, by simp only [𝓕]; nlinarith⟩⟩
  · have := C.fast_start
    simp only [𝓕, l]
    polytime
  · have first : Projection.apply (fun i => C.start m ((C.bits m).get i)) (cubePoint x : _ → W.𝔽 κ) =
        cubePoint (C.state x 0) := funext fun i => by
      simp only [Projection.apply, cubePoint, state, C.run_zero]
      cases C.start m ((C.bits m).get i) <;> rfl
    refine (congrFun (sequence_eq (l m) (Nat.zero_le _)) _).trans ?_
    rw [stage, source_join, target_join, first]
    exact ((matrix m κ).1.iterate_square (l m) _ fun _ => true).trans (by simp [atLength, C.mem_iff_iterate, l])

end Computation

end MALowerBound
