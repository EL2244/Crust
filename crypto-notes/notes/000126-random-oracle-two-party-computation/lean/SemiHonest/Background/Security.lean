import SemiHonest.Background.LookAlike

/-!
# Security, correctness and privacy

For a deterministic task, security by simulation (Definition 6.1) amounts to correctness and privacy (Definition 8.1). These
are the two remarks that follow Definition 8.1.
-/

noncomputable section
namespace SemiHonest
namespace Protocol
open Classical

variable {X Y OA OB : Type} {P : Protocol X Y OA OB} {F : Task X Y OA OB} {fA : X → Y → OA} {fB : X → Y → OB}
  {dom : Set (X × Y)} {T T' : ℕ} {δ δ' : ℝ}

theorem QueriesAtMost.mono (h : P.QueriesAtMost T) (le : T ≤ T') : P.QueriesAtMost T' :=
  fun H t len => (h H t len).imp (fun h x r => (h x r).trans le) fun h y s => (h y s).trans le

theorem Secure.mono (h : P.Secure F T δ) (fewer : T' ≤ T) (le : δ ≤ δ') : P.Secure F T' δ' :=
  let ⟨simA, simB, h⟩ := h
  ⟨simA, simB, fun x y => ⟨(h x y).1.mono fewer le, (h x y).2.mono fewer le⟩⟩

theorem Correct.mono (h : P.Correct dom fA fB δ) (le : δ ≤ δ') : P.Correct dom fA fB δ' :=
  fun x y mem => (h x y mem).trans le

theorem Private.mono (h : P.Private dom fA fB T δ) (fewer : T' ≤ T) (le : δ ≤ δ') : P.Private dom fA fB T' δ' :=
  ⟨fun x y y' m m' e => (h.1 x y y' m m' e).mono fewer le, fun x x' y m m' e => (h.2 x x' y m m' e).mono fewer le⟩

/-- The outputs of a secure protocol have nearly the distribution that the task prescribes. -/
theorem Secure.close_outputs (h : P.Secure F T δ) (x : X) (y : Y) : Close δ ((P.execute x y).map (·.outputs)) (F x y) := by
  obtain ⟨simA, simB, h⟩ := h
  simpa using (h x y).1.close_snd.map Prod.snd

theorem Secure.toCorrect (h : P.Secure (evaluation fA fB) T δ) : P.Correct dom fA fB δ := fun x y _ => by
  simpa [evaluation, Law.pr_pure] using (h.close_outputs x y).pr_le (· ≠ (fA x y, fB x y))

/-- On two adjacent pairs of inputs, the simulator receives the same input and output. -/
theorem Secure.toPrivate (h : P.Secure (evaluation fA fB) T δ) : P.Private dom fA fB T (2 * δ) := by
  obtain ⟨simA, simB, h⟩ := h
  have alice (x y) : LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewA)) (simA x (fA x y)) :=
    (h x y).1.map Prod.fst
  have bob (x y) : LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewB)) (simB y (fB x y)) :=
    (h x y).2.map Prod.fst
  rw [two_mul]
  exact ⟨fun x y y' _ _ e => (e ▸ alice x y).trans (alice x y').symm, fun x x' y _ _ e => (e ▸ bob x y).trans (bob x' y).symm⟩

/-- A correct and private protocol is secure. The simulator runs the protocol with any input of the other party that fits the
output. -/
theorem Private.toSecure {ε : ℝ} (h : P.Private .univ fA fB T δ) (correct : P.Correct .univ fA fB ε) :
    P.Secure (evaluation fA fB) T (ε + δ) := by
  have right {α : Type} (x y) (view : P.Execution → α) :
      LookAlike T ε ((P.execute x y).map fun e => (e.oracle, view e, e.outputs))
        ((P.execute x y).map fun e => (e.oracle, view e, fA x y, fB x y)) :=
    .of_close ((close_map_map _ _ _).mono ((Law.pr_mono _ fun e => mt fun right => by rw [right]).trans (correct x y trivial)))
  refine ⟨fun x o => if h : ∃ y, fA x y = o then (P.execute x h.choose).map fun e => (e.oracle, e.viewA)
      else P.alice.tape.map fun r => (default, ⟨x, r, [], []⟩),
    fun y o => if h : ∃ x, fB x y = o then (P.execute h.choose y).map fun e => (e.oracle, e.viewB)
      else P.bob.tape.map fun s => (default, ⟨y, s, [], []⟩), fun x y => ⟨?_, ?_⟩⟩
  · have fits : ∃ y', fA x y' = fA x y := ⟨y, rfl⟩
    simp only [evaluation, Law.pure_bind, dite_eq_left fits]
    exact (right x y (·.viewA)).trans ((h.1 x y _ trivial trivial fits.choose_spec.symm).map fun u => (u, fA x y, fB x y))
  · have fits : ∃ x', fB x' y = fB x y := ⟨x, rfl⟩
    simp only [evaluation, Law.pure_bind, dite_eq_left fits]
    exact (right x y (·.viewB)).trans ((h.2 x _ y trivial trivial fits.choose_spec.symm).map fun u => (u, fA x y, fB x y))

end Protocol

theorem security_is_privacy : SecurityIsPrivacy := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun secure => ⟨secure.toCorrect, secure.toPrivate⟩, fun correct priv => priv.toSecure correct⟩

end SemiHonest
