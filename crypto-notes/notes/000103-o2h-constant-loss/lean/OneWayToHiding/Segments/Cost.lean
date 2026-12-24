import OneWayToHiding.Segments.Amplifier
import OneWayToHiding.Measured.Extractors

/-! # What amplifying a segment costs -/

noncomputable section
namespace OneWayToHiding.Segments
open Matrix Shared.Quantum Function
variable {a b : ℕ} {A : Attacker a b} {Q K : Type}

/-- The prices at which a query also pays for its test and for the gates that handle its flag. -/
def watching (p : Prices) : Prices := { p with query := p.query + (p.test + 5) }

theorem cost_watching (p : Prices) (C : Circuit a b Q) : C.cost (watching p) = C.cost p + C.queries * (p.test + 5) := by
  induction C with
  | nil => simp
  | cons o C ih =>
    rw [Circuit.cost_cons, ih]
    cases o <;> simp [Operation.cost, Operation.queries, watching] <;> ring

/-- End each segment as soon as it costs at least `B`. -/
theorem exists_segments (p : Prices) {B T₁ : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T₁) (one : ∀ o : Operation a b Q, o.cost p ≤ T₁) (s : ℕ)
    (C : Circuit a b Q) (total : C.cost p ≤ (s + 1) * B) :
    ∃ segments : List (Circuit a b Q), segments.length = s + 1 ∧ segments.flatten = C ∧ ∀ C ∈ segments, C.cost p ≤ B + T₁ := by
  have first (C : Circuit a b Q) (B : ℝ) (h : 0 ≤ B + T₁) :
      ∃ C₁ C₂ : Circuit a b Q, C = C₁ ++ C₂ ∧ C₁.cost p ≤ B + T₁ ∧ (C₂ = [] ∨ B ≤ C₁.cost p) := by
    induction C generalizing B with
    | nil => exact ⟨[], [], rfl, by simpa using h, .inl rfl⟩
    | cons o C ih =>
      rcases le_total B 0 with done | more
      · exact ⟨[], _, rfl, by simpa using h, .inr (by simpa using done)⟩
      · obtain ⟨C₁, C₂, rfl, le, ge⟩ := ih (B - o.cost p) (by linarith [one o])
        refine ⟨o :: C₁, C₂, rfl, ?_, ge.imp_right fun ge => ?_⟩ <;> rw [Circuit.cost_cons, Nat.cast_add] <;> linarith
  induction s generalizing C with
  | zero => exact ⟨[C], rfl, by simp, List.forall_mem_singleton.2 (by rw [Nat.cast_zero] at total; linarith)⟩
  | succ s ih =>
    obtain ⟨C₁, C₂, rfl, le, ge⟩ := first C B (add_nonneg hB hT)
    obtain ⟨segments, length, rfl, small⟩ := ih C₂ (by
      rcases ge with rfl | ge
      · rw [Circuit.cost_nil, Nat.cast_zero]; positivity
      · rw [Circuit.cost_append] at total; push_cast at total; linarith)
    exact ⟨C₁ :: segments, congrArg (· + 1) length, List.flatten_cons, List.forall_mem_cons.2 ⟨le, small⟩⟩

theorem cost_step (p : Prices) (x : Operation a b A.Qubit × K) : (step x).cost p = x.1.cost p + x.1.queries * p.test := by
  obtain ⟨o, k⟩ := x
  cases o <;> simp [step, Instruction.cost, Operation.queries, add_comm]

theorem cost_pass (p : Prices) (F : Flagged A K) :
    (pass F).cost p = Circuit.cost p (F.map Prod.fst) + Circuit.queries (F.map Prod.fst) * p.test := by
  induction F with
  | nil => simp [pass]
  | cons x F ih => simp [pass_cons, ih, cost_step]; ring

theorem accessesOf_step (x : Operation a b A.Qubit × K) : (step x).AccessesOf Embedding.inl [x.1] := fun m' hm => by
  obtain ⟨o, k⟩ := x
  obtain ⟨m, rfl, e⟩ := Instruction.access_eq_hers (m' := m') (o := o) (by cases o <;> simpa [step] using hm)
  exact ⟨m, .head _, e⟩

theorem accessesOf_pass (F : Flagged A K) : (pass F).AccessesOf Embedding.inl (F.map Prod.fst) := fun m' hm =>
  let ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
  ((accessesOf_step x).mono fun _ h => List.mem_map.2 ⟨x, hx, (List.mem_singleton.1 h).symm⟩) m' hm

variable [Fintype K] [DecidableEq K]

theorem cost_reflect (p : Prices) (F : Flagged A K) (k : Option K) :
    (reflect F k).cost p = 2 * Circuit.queries (F.map Prod.fst) + 1 := by
  induction F generalizing k with
  | nil => rfl
  | cons x F ih =>
    obtain ⟨o, j⟩ := x
    cases o <;> simp [reflect, marking, ih, Instruction.cost, Operation.cost, Operation.queries]
    ring

theorem cost_finish (p : Prices) (F : Flagged A K) (k : Option K) :
    (finish F k).cost p = Circuit.cost p (F.map Prod.fst) + Circuit.queries (F.map Prod.fst) * (p.test + 4) := by
  induction F generalizing k with
  | nil => simp [finish]
  | cons x F ih =>
    obtain ⟨o, j⟩ := x
    cases o <;>
      simp [finish, marking, report, ih, cost_step, Instruction.cost, Operation.cost, Operation.queries, Operation.inv] <;> ring

theorem cost_amplify (p : Prices) (j : ℕ) (F : Flagged A K) :
    (amplify j F).cost p ≤ Circuit.cost (watching p) (F.map Prod.fst) + j * (Circuit.cost (watching p) (F.map Prod.fst) + 1) := by
  induction j generalizing F with
  | zero => simp only [amplify, cost_finish, cost_watching, mul_add]; omega
  | succ j ih =>
    have rest := ih F.inv
    have one := cost_watching p (F.map Prod.fst)
    rw [Flagged.map_fst_inv, Circuit.cost_inv] at rest
    rw [mul_add] at one
    simp only [amplify, Program.cost_append, cost_reflect, cost_pass, Flagged.map_fst_inv, Circuit.cost_inv, Circuit.queries_inv]
    rw [add_one_mul j]; omega

theorem accessesOf_amplify (j : ℕ) (F : Flagged A K) : (amplify j F).AccessesOf Embedding.inl (F.map Prod.fst) := by
  have reflects (F : Flagged A K) (k m) : .apply (.access m) ∉ reflect F k := by
    fun_induction reflect F k <;> simp_all [marking]
  have finishes (F : Flagged A K) (k m) (h : .apply (.access m) ∈ finish F k) : .apply (.access m) ∈ pass F.inv := by
    induction F generalizing k with
    | nil => exact h
    | cons x F ih =>
      obtain ⟨o, j⟩ := x
      rw [pass_inv_cons, List.mem_append]
      cases o <;> simp [finish, marking, report] at h <;> exact h.imp_left (ih _)
  have back {P : Program a b (A.Qubit ⊕ Wire K)} {F : Flagged A K} (h : P.AccessesOf Embedding.inl (F.inv.map Prod.fst)) :
      P.AccessesOf Embedding.inl (F.map Prod.fst) := h.mono fun m => by rw [Flagged.map_fst_inv, Circuit.access_mem_inv]; exact id
  induction j generalizing F with
  | zero => exact back fun m h => accessesOf_pass F.inv m (finishes F none m h)
  | succ j ih =>
    exact back ((Program.AccessesOf.append (fun m h => (reflects F none m h).elim) (accessesOf_pass F.inv)).append (ih F.inv))

/-- **The algorithm of Definition 13.1,** for one value of its random choices: make the measured run through `before`, giving up
if it stops, and then `j` passes through `segment`. -/
theorem exists_program (p : Prices) {before segment : Circuit a b A.Qubit} (h : before ++ segment <+: A.thereAndBack) (j : ℕ) :
    ∃ P : Program a b (A.Qubit ⊕ Wire (Fin A.thereAndBack.length)),
      P.cost p ≤ 2 * A.circuit.cost (watching p) + 1 + j * (segment.cost (watching p) + 1) ∧ P.memory ≤ A.circuit.memory ∧
      ∀ (e : Environment A) goal, e.S ⊆ goal →
        let Y := segment.watched e.O e.side e.S
        let Φ := before.watched e.O e.side e.S *ᵥ e.start
        P.outputs e.O e.side e.S goal (sideBySide e.start zeros) = normSq Φ - normSq (unflagged Y j Φ (Y *ᵥ Φ)) := by
  obtain ⟨rest, whole⟩ := h
  obtain ⟨F, nodup, hF⟩ : ∃ F : Flagged A (Fin A.thereAndBack.length), (F.map Prod.snd).Nodup ∧ F.map Prod.fst = segment.inv := by
    have short : segment.inv.length ≤ A.thereAndBack.length := by simp [← whole, Circuit.inv]; omega
    refine ⟨segment.inv.zip ((List.finRange _).take segment.inv.length), ?_, List.map_fst_zip (by simp [short])⟩
    rw [List.map_snd_zip (by simp [short])]
    exact (List.nodup_finRange _).sublist (List.take_sublist ..)
  refine ⟨watch false .stop before ++ amplify j F, ?cost, Program.AccessesOf.memory_le (e := Embedding.inl) ?memory, ?success⟩
  case cost =>
    have passes := cost_amplify p j F
    have way := cost_watching p before
    rw [hF, Circuit.cost_inv] at passes
    rw [mul_add] at way
    rw [← A.cost_thereAndBack, ← congrArg (Circuit.cost (watching p)) whole, Program.cost_append, cost_watch,
      mul_add before.queries]
    simp only [Circuit.cost_append]; omega
  case memory =>
    refine Program.AccessesOf.mono (((accessesOf_watch _ _ _).mono ?_).append ((accessesOf_amplify j F).mono ?_))
      A.access_mem_thereAndBack
    · exact fun m hm => whole ▸ by simp [hm]
    · exact fun m hm => whole ▸ by simp [(Circuit.access_mem_inv ..).1 (hF ▸ hm)]
  case success =>
    intro e goal sub
    obtain ⟨state, silent⟩ := watch_withAncilla e.O e.side e.S false (t := (.stop : Wire (Fin A.thereAndBack.length)))
      (c := fun _ => false) rfl before e.start
    refine (Program.outputs_append _ _ _ _ _ _ (withAncilla e.start fun _ => false)).trans ?_
    rw [silent goal sub, state, outputs_amplify j nodup _ sub hF]; exact zero_add _

end OneWayToHiding.Segments
