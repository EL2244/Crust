import ConcreteGap.Halves.Defs
import ConcreteGap.Halves.Gift
import ConcreteGap.Halves.Subfunctions

/-!
# A colored network takes turns

The gift is short. It is a subfunction of the gates of the working half in the interval, whose parameters are what this half
knew before, and three gates hold only two bits. So a sequence of turns gives all that `TakesTurns` asks for.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

variable {X B T : Type} [Fintype X] {N : Network X}

/-- The vertices in `L` form a circuit, in which the forks cost nothing. -/
theorem Network.Program.exists_circuit (P : N.Program) (L : Finset X) (computed : ∀ v ∈ L, v ∉ N.inputs) {α : Type}
    {A : Set (α → F2)} (given : α → X → F2) (hA : ∀ v, (given · v) ∈ A) :
    ∃ D ≤ #(L ∩ N.gates), ∃ S, AddGates A D S ∧ ∀ v, (fun a => P.eval L (given a) v) ∈ S := by
  suffices ∀ n, ∃ D ≤ #{v ∈ L ∩ N.gates | N.time v < n}, ∃ S, AddGates A D S ∧
      ∀ v, N.time v < n → (fun a => P.eval L (given a) v) ∈ S by
    obtain ⟨D, few, S, circuit, wires⟩ := this (univ.sup N.time + 1)
    exact ⟨D, few.trans (card_filter_le _ _), S, circuit, fun v => wires v (Nat.lt_succ_of_le (le_sup (mem_univ v)))⟩
  intro n
  induction n with
  | zero => exact ⟨0, Nat.zero_le _, A, .start, nofun⟩
  | succ n ih =>
    obtain ⟨D, few, S, circuit, wires⟩ := ih
    have more : ({v ∈ L ∩ N.gates | N.time v < n} : Finset X) ⊆ {v ∈ L ∩ N.gates | N.time v < n + 1} := fun _ => by grind
    by_cases done : ∀ v, N.time v = n → (fun a => P.eval L (given a) v) ∈ S
    · exact ⟨D, few.trans (card_le_card more), S, circuit, fun v hv => (Nat.lt_succ_iff_lt_or_eq.1 hv).elim (wires v) (done v)⟩
    push Not at done
    obtain ⟨v, rfl, missing⟩ := done
    -- The missing vertex is neither given nor a fork.
    have hL : v ∈ L := by_contra fun h => missing (by simpa only [P.eval_of_notMem h] using circuit.subset (hA v))
    have gate : #(N.args v) = 2 := by
      have : #(N.args v) ≠ 0 := fun h => computed v hL (N.mem_inputs.2 (card_eq_zero.1 h))
      have : #(N.args v) ≠ 1 := fun h => (card_eq_one.1 h).elim fun u hu => missing <| by
        simpa only [P.eval_of_mem hL, P.rule_fork v u _ hu] using wires u (N.time_lt v u (by simp [hu]))
      have := N.card_args v
      omega
    obtain ⟨u, w, -, args⟩ := card_eq_two.1 gate
    refine ⟨D + 1, few.trans_lt (card_lt_card ⟨more, fun h => ?_⟩), _,
      circuit.gate (fun a b => P.rule v fun i => if i = u then a else b) (wires u (N.time_lt v u (by simp [args])))
        (wires w (N.time_lt v w (by simp [args]))), fun v' hv' => ?_⟩
    · simpa using h (mem_filter.2 ⟨mem_inter.2 ⟨hL, N.mem_gates.2 gate⟩, Nat.lt_succ_self _⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with lt | same
      · exact .inr (wires v' lt)
      · obtain rfl := N.time_injective same
        exact .inl (funext fun a => (P.eval_of_mem hL).trans (P.rule_congr _ _ _ (by grind)))

/-- The values of a function can be numbered. -/
theorem exists_numbering {α β : Type} [Finite α] (f : α → β) :
    ∃ code : α → ℕ, (∀ a, code a + 1 ≤ (Set.range f).ncard) ∧ ∀ a b, code a = code b ↔ f a = f b :=
  ⟨fun a => Finite.equivFin (Set.range f) ⟨f a, a, rfl⟩, fun _ => Fin.isLt _,
    fun _ _ => Fin.val_inj.trans ((Equiv.injective _).eq_iff.trans Subtype.ext_iff)⟩

/-- **The gift is short:** `0.667` bits for each gate in the interval, and one bit for each exit. -/
theorem Turn.ncard_gifts_le {clock : N.Clock} (t : Turn clock) (P : N.Program) :
    ((Set.range (t.gift P)).ncard : ℝ) ≤ 2 ^ (0.667 * #(t.active ∩ N.gates) + #t.exits : ℝ) := by
  obtain ⟨D, few, S, circuit, wires⟩ := P.exists_circuit t.active (fun v hv => (Turn.mem_active.1 hv).2.2.2)
    (A := separated (X → F2) (X → F2)) (fun a u => if u ∈ t.side then P.value a.1 u else a.2 u) fun u => by
      by_cases h : u ∈ t.side <;> simp [separated, h]
  refine (ncard_subfunctions_le circuit (t.gift P) fun u => wires u).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [Fintype.card_coe]
  gcongr

/-- Whatever its gates compute, the network takes `K` turns in which `E j` bits stay hidden. Its input `v` is the bit
`name v` of the seed or of the string. -/
def Network.HasTurns (N : Network X) (name : X → B ⊕ T) (K : ℕ) (δ E : ℕ → ℝ) : Prop :=
  ∃ (I : ℕ → Finset T) (g : ℕ → ℝ), (∀ j < K, E j ≤ (1 - δ j) * #(I j) - g j) ∧
    ∀ P : N.Program, ∃ gift, TakesTurns K I g gift fun σ t => P.value (Sum.elim σ t ∘ name) N.output

omit [Fintype X] in
theorem elim_add_comp (name : X → B ⊕ T) (σ : B → F2) (t d : T → F2) :
    Sum.elim σ (t + d) ∘ name = Sum.elim σ t ∘ name + Sum.elim (0 : B → F2) d ∘ name :=
  funext fun v => by rcases h : name v <;> simp [h]

/-- **The halves take turns.** The first turn starts at the beginning, and regards the seed as sent by the other half. -/
theorem Network.hasTurns_of_turns [Fintype T] (name : X → B ⊕ T) {K : ℕ} (hK : 0 < K) {clock : N.Clock}
    (turn : ℕ → Turn clock) (ordered : ∀ j, (turn j).stop ≤ (turn j).next)
    (alternate : ∀ j, j + 1 < K → (turn j).Precedes (turn (j + 1))) (start : (turn 0).start = 0)
    (seed : ∀ v ∈ N.inputs, (turn 0).half v → (name v).isRight) (stop : clock.time N.output < (turn (K - 1)).stop)
    {δ E : ℕ → ℝ} (hδ : ∀ j < K, δ j ≤ 1) (hidden : ∀ j < K, E j ≤
      (1 - δ j) * (Fintype.card T - #{v ∈ (turn j).exposed | (name v).isRight}) -
        (0.667 * #((turn j).active ∩ N.gates) + #(turn j).exits)) : N.HasTurns name K δ E := by
  let I (j : ℕ) : Finset T := {i | ∀ v ∈ (turn j).exposed, name v ≠ .inr i}
  refine ⟨I, fun j => 0.667 * #((turn j).active ∩ N.gates) + #(turn j).exits, fun j hj => (hidden j hj).trans ?_, fun P => ?_⟩
  · have : #(I j)ᶜ ≤ #{v ∈ (turn j).exposed | (name v).isRight} := by
      refine le_trans (card_le_card_of_injOn Sum.inr (fun i hi => ?_) Sum.inr_injective.injOn) (card_image_le (f := name))
      obtain ⟨v, exposed, named⟩ : ∃ v ∈ (turn j).exposed, name v = .inr i := by simpa [I] using hi
      exact mem_image.2 ⟨v, by simp [exposed, named], named⟩
    have : (Fintype.card T : ℝ) ≤ #(I j) + #{v ∈ (turn j).exposed | (name v).isRight} := by
      rw [card_compl] at this
      exact_mod_cast (by omega : Fintype.card T ≤ #(I j) + #{v ∈ (turn j).exposed | (name v).isRight})
    linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 (hδ j hj))]
  choose code short faithful using fun j => exists_numbering ((turn j).gift P)
  have same {j σ t d} (h : Unnoticed (I j) (fun t => code j (Sum.elim σ t ∘ name)) t d) :
      (turn j).Same P (Sum.elim σ t ∘ name + Sum.elim (0 : B → F2) d ∘ name) (Sum.elim σ t ∘ name) := by
    refine ⟨fun v exposed => ?_, elim_add_comp name σ t d ▸ (faithful j _ _).1 h.2⟩
    rcases named : name v with i | i
    · simp [named]
    · simp [named, h.1 i fun hi => (mem_filter.1 hi).2 v exposed named]
  refine ⟨fun j σ t => code j (Sum.elim σ t ∘ name), fun j _ σ t => ?_, fun σ σ' t d h => ⟨h.1, ?_⟩,
    fun j hj σ t e d he hd => ⟨hd.1, (faithful _ _ _).2 ?_⟩, fun σ t d h => ?_⟩
  · exact le_trans (by exact_mod_cast short j _) ((turn j).ncard_gifts_le P)
  · have blind (t) : code 0 (Sum.elim σ' t ∘ name) = code 0 (Sum.elim σ t ∘ name) := by
      refine (faithful _ _ _).2 (Turn.gift_congr fun v works _ known => ?_)
      have input := known.resolve_left (by omega)
      obtain ⟨i, named⟩ := Sum.isRight_iff.1 (seed v input works)
      simp [P.value_input input, named]
    exact (blind _).trans (h.2.trans (blind _).symm)
  · rw [elim_add_comp, elim_add_comp]
    exact (alternate j hj).rectangle (ordered _) (ordered _) (same he) (same hd)
  · rw [elim_add_comp]
    exact (same h).value_eq (ordered _) _ stop fun works => Turn.mem_exits.2 ⟨works, stop, .inl rfl⟩

end ConcreteGap
