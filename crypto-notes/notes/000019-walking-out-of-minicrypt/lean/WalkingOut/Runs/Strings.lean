import WalkingOut.Runs.Layouts

/-!
# A protocol of small size can be simulated on strings

A circuit can be run on any bits, whether or not they stand for an element of its domain. So it costs nothing to write
the messages of a protocol as strings.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
variable {A B M A' B' M' Y : Type} [Bits A] [Bits B] [Bits M] [Bits A'] [Bits B'] [Bits M'] [Bits Y] {O : GateSet}
  {T T' U w : ℕ} {δ δ' : ℝ}

/-- One step of a party, which it takes after `i` messages whenever `due i` holds, can be taken from its coins and the
written messages. -/
theorem exists_simulating_step [AddCommGroup Y] [LinearBits Y] {write : M → M'} (layout : IsLayout write) {f : A' → A}
    (draw : HasCircWith O f U) (step : A → List M → Y) (due : ℕ → Prop)
    (size : ∀ i, due i → HasCircWith O (fun x : A × (Fin i → M) => step x.1 (.ofFn x.2)) T) :
    ∃ step' : A' → List M' → Y,
      (∀ i, due i → HasCircWith O (fun x : A' × (Fin i → M') => step' x.1 (.ofFn x.2)) (T + U)) ∧
      ∀ a t, due t.length → step' a (t.map write) = step (f a) t := by
  -- For each `i`, feed the circuit with the bits of `f a` and the bits that are read from the messages.
  have each (i : ℕ) (now : due i) : ∃ F : A' × (Fin i → M') → Y, HasCircWith O F (T + U) ∧
      ∀ a (t : Fin i → M), F (a, fun k => write (t k)) = step (f a) (.ofFn t) := by
    obtain ⟨F, circuit, computes⟩ := (IsLayout.id.prodMap (layout.entries (Fin i))).exists_circuit (size i now)
    have coins : HasCircWith O (fun x : A' × (Fin i → M') => (f x.1, x.2)) (U + 0) :=
      (draw.comp_proj IsProj.id.fst).prodMk IsProj.id.snd.with
    exact ⟨_, circuit.comp coins, fun a t => computes (f a, t)⟩
  choose! F circuit computes using each
  let step' (a : A') (t : List M') : Y := F t.length (a, t.get)
  have on_tuple (a : A') {i : ℕ} (t : Fin i → M') : step' a (.ofFn t) = F i (a, t) :=
    congrArg (fun s => F s.1 (a, s.2)) (List.equivSigmaTuple.apply_symm_apply ⟨i, t⟩)
  refine ⟨step', fun i now => (circuit i now).congr fun x => on_tuple x.1 x.2, fun a => ?_⟩
  refine List.forall_iff_forall_tuple.2 fun i t now => ?_
  rw [List.map_ofFn, on_tuple]
  exact computes i (by simpa using now) a t

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite A'] [Nonempty A'] [Finite B'] [Nonempty B']
  {P : Protocol A B M F2}

theorem HasSize.mono (h : HasSize O P T) (le : T ≤ T') : HasSize O P T' where
  uniform := h.uniform
  messages := ⟨h.messages.1, h.messages.2.trans le⟩
  short := by have := h.short; omega
  sayA i lt even := (h.sayA i lt even).mono le
  sayB i lt odd := (h.sayB i lt odd).mono le
  keyA := h.keyA.mono le
  keyB := h.keyB.mono le

/-- **Simulation on strings.** The parties draw their secrets from new coins with the circuits `f` and `g`, and send
strings of `w` bits. The size grows only by that of `f` and `g`. -/
theorem HasSize.on_strings (h : HasSize O P T) {f : A' → A} {g : B' → B} (size_f : HasCircWith O f U)
    (size_g : HasCircWith O g U) (close_f : Close δ (law f) (unif A)) (close_g : Close δ' (law g) (unif B))
    (room : T + U ≤ w) (short : len A' ≤ w ∧ len B' ≤ w) :
    ∃ P' : Protocol A' B' (Str w) F2,
      P'.messages = P.messages ∧ HasSize O P' w ∧ Implements (execution P') (execution P) (δ + δ') := by
  obtain ⟨write, layout⟩ := exists_layout (V := M) (w := w) (by have := h.short; omega)
  obtain ⟨sayA, size_sayA, same_sayA⟩ := exists_simulating_step layout size_f (fun a t => write (P.sayA a t))
    (fun i => i < P.messages ∧ Even i) fun i due => (h.sayA i due.1 due.2).proj_comp layout.wires
  obtain ⟨sayB, size_sayB, same_sayB⟩ := exists_simulating_step layout size_g (fun b t => write (P.sayB b t))
    (fun i => i < P.messages ∧ Odd i) fun i due => (h.sayB i due.1 due.2).proj_comp layout.wires
  obtain ⟨keyA, size_keyA, same_keyA⟩ :=
    exists_simulating_step layout size_f P.keyA (· = P.messages) fun | _, rfl => h.keyA
  obtain ⟨keyB, size_keyB, same_keyB⟩ :=
    exists_simulating_step layout size_g P.keyB (· = P.messages) fun | _, rfl => h.keyB
  let P' : Protocol A' B' (Str w) F2 :=
    { secretA := unif A', secretB := unif B', messages := P.messages, sayA, sayB, keyA, keyB }
  have simulates : Simulates P' P f g write := ⟨rfl, same_sayA, same_sayB, same_keyA, same_keyB⟩
  have size : HasSize O P' w :=
    { uniform := ⟨rfl, rfl⟩
      messages := ⟨h.messages.1, h.messages.2.trans (by omega)⟩
      short := ⟨short.1, short.2, by simp⟩
      sayA i lt even := (size_sayA i ⟨lt, even⟩).mono room
      sayB i lt odd := (size_sayB i ⟨lt, odd⟩).mono room
      keyA := (size_keyA _ rfl).mono room
      keyB := (size_keyB _ rfl).mono room }
  exact ⟨P', rfl, size, simulates.implements layout (h.uniform.1 ▸ close_f) (h.uniform.2 ▸ close_g)⟩

end WalkingOut
