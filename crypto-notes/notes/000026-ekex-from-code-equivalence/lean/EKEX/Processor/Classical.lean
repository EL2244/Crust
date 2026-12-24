import EKEX.Processor.Decides
import EKEX.Processor.Control
import Shared.Probability.Uniform

/-! # Unrolling a classical processor

The ticks are those of the quantum case. Each sequence of coins gives one machine, and the processor behaves as their mean. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {n k k' L T a q g a' q' g' s cost : ℕ} {In Shown K W X β : Type} [Bits In] [Bits Shown] [Bits K] [Bits β] [Fintype W]

/-- A machine computes `V` from the classical data, the registers and the store. -/
def Follows (κ : Keeper n k L k' X β) (a q g : ℕ) (V : Hash → X × K → (W → Bool) × Store k (Fin n × Fin L) → Bool) : Prop :=
  ∃ r : Hash → Memory k' → (K × (W → Bool)) × β → Bool, Decides (n := n) a q g (fun H _ => r H) ∧
    ∀ H c s, r H (κ.memory c.1 s.2) ((c.2, s.1), κ.wires c.1 s.2) = V H c s

/-- The machine carries out an access of the processor, if one is due, with `cost` operations. -/
def Keeper.Answers (κ : Keeper n k L k' X β) (port : Port k ↪ W) (cost : ℕ) : Prop :=
  ∀ {a q g} {V : Hash → X × Control n k → (W → Bool) × Store k (Fin n × Fin L) → Bool}, Follows κ a q g V →
    Follows κ (a + 1) q (g + cost) fun H c s => V H c (if c.2.1 then accessVia port (home (κ.present c.1) c.2.2.2.2) s else s)

namespace Follows
variable {κ : Keeper n k L k' X β} {V : Hash → X × K → (W → Bool) × Store k (Fin n × Fin L) → Bool}

theorem mono (h : Follows κ a q g V) (le : a ≤ a' ∧ q ≤ q' ∧ g ≤ g') : Follows κ a' q' g' V := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem output (out : W) : Follows κ 0 0 0 fun _ (_ : X × K) s => s.1 out :=
  ⟨fun _ _ y => y.1.2 out, .output (by fun_prop), fun _ _ _ => rfl⟩

/-- A circuit changes the classical data and the registers. -/
theorem circuit (h : Follows κ a q g V) {F : K × (W → Bool) → K × (W → Bool)} (hF : HasCirc F s) :
    Follows κ a q (g + s) fun H (c : X × K) y => V H (c.1, (F (c.2, y.1)).1) ((F (c.2, y.1)).2, y.2) :=
  have ⟨r, decides, same⟩ := h
  ⟨fun H m y => r H m (F y.1, y.2), decides.circuit (Circuit.pair (hF.comp_proj IsProj.id.fst) Circuit.snd),
    fun H c y => same H (c.1, (F (c.2, y.1)).1) ((F (c.2, y.1)).2, y.2)⟩

/-- The same with the answer to a query. -/
theorem query (h : Follows κ a q g V) (input : Fin 1088 → W) {F : (K × (W → Bool)) × Block → K × (W → Bool)} (hF : HasCirc F s) :
    Follows κ a (q + 1) (g + s + 1088) fun H (c : X × K) y =>
      V H (c.1, (F ((c.2, y.1), H fun i => y.1 (input i))).1) ((F ((c.2, y.1), H fun i => y.1 (input i))).2, y.2) :=
  have ⟨r, decides, same⟩ := h
  have all := IsProj.id (α := ((K × (W → Bool)) × β) × Block)
  ⟨fun H m y => r H m (F (y.1, H fun i => y.1.2 (input i)), y.2),
    (decides.circuit (Circuit.pair (hF.comp_proj (all.fst.fst.prodMk all.snd)) (all.fst.snd.hasCirc (s := 0)))).query
      (input := fun y i => y.1.2 (input i)) (by fun_prop),
    fun H c y => let z := F ((c.2, y.1), H fun i => y.1 (input i)); same H (c.1, z.1) (z.2, y.2)⟩

end Follows

/-- The registers after the query, if one is due. -/
def answered (E : Processor k In) (H : Hash) (waits : Bool) (z : E.Registers) : E.Registers :=
  if waits then overwrite (Embedding.inr.trans E.hash) (H fun i => z (E.hash (.inl i))) z else z

/-- **The last `t` ticks.** -/
theorem classical_ticks (range : InRange n k T) (E : ClassicalProcessor k In) {κ : Keeper n k E.cells k' X β}
    (serves : κ.Answers E.port cost) (t : ℕ) (le : t ≤ T) :
    ∃ μ : Law _, (∀ V ∈ μ.support, Follows κ t (t / 2 ^ 10) (t * cost + 2 ^ 69 * t) V) ∧
      ∀ H deliver x (due waits : Bool) e asked (starts : Starts n k) (s : E.Registers × _), e ≤ t → (waits → e < 2 ^ 10 * (t / 2 ^ 10)) →
        Ready deliver (κ.present x) e asked starts s.2 → (μ.pr fun V => V H (x, due, lowDigits 140 e, waits, starts) s) =
          E.run H deliver e asked (answered E.toProcessor H waits s.1, s.2 ∘ home (κ.present x) starts) := by
  have few := E.few
  induction t with
  | zero =>
    refine ⟨.pure fun _ _ s => s.1 E.output, fun V mem => ?_, fun H _ _ _ waits e _ _ _ ended waiting _ => ?_⟩
    · rw [Law.support_pure, Finset.mem_singleton] at mem
      exact mem ▸ (Follows.output _).mono (by omega)
    · rw [answered, ite_eq_right fun h => by have := waiting h; omega, Nat.le_zero.1 ended, ClassicalProcessor.run, Law.pr_eq, Law.ex_pure]
  | succ t ih =>
    -- The query, if this tick has one.
    obtain ⟨μ, follows, same⟩ : ∃ μ : Law _, (∀ V ∈ μ.support, Follows κ t ((t + 1) / 2 ^ 10) (t * cost + 2 ^ 69 * t + 2 ^ 46) V) ∧
        ∀ H deliver x (due waits : Bool) e asked (starts : Starts n k) (s : E.Registers × _), e ≤ t → (waits → e < 2 ^ 10 * ((t + 1) / 2 ^ 10)) →
          Ready deliver (κ.present x) e asked starts s.2 → (μ.pr fun V => V H (x, due, lowDigits 140 e, waits, starts) s) =
            E.run H deliver e asked (answered E.toProcessor H waits s.1, s.2 ∘ home (κ.present x) starts) := by
      obtain ⟨μ, follows, same⟩ := ih (by omega)
      by_cases no : (t + 1) / 2 ^ 10 = t / 2 ^ 10
      · exact no ▸ ⟨μ, fun V mem => (follows V mem).mono (by omega), same⟩
      have writes := hasCirc_overwrite (Embedding.inr.trans E.hash)
      have answers : HasCirc (fun y : (Control n k × E.Registers) × Block =>
        (settle y.1.1, if y.1.1.2.2.1 then overwrite (Embedding.inr.trans E.hash) y.2 y.1.2 else y.1.2)) (2 ^ 45) := by circuit [settle]
      refine ⟨μ.map fun V H c s => V H (c.1, settle c.2) (answered E.toProcessor H c.2.2.2.1 s.1, s.2), fun _ possible => ?_,
        fun H deliver x due waits e asked starts s le _ => same H deliver x due false e asked starts (answered _ H waits s.1, s.2) le nofun⟩
      obtain ⟨V, mem, rfl⟩ := Law.mem_support_map.1 possible
      exact ((follows V mem).query (fun i => E.hash (.inl i)) answers).mono (by omega)
    let computed (coins : E.Registers) (c : Control n k) (z : E.Registers) := if active t c then E.step (z, coins) else z
    refine ⟨(unif E.Registers).bind fun coins => μ.map fun V H c s =>
      let z := computed coins c.2 s.1
      let c' := react E.toProcessor t c.2 z
      V H (c.1, c') (if c'.1 then accessVia E.port (home (κ.present c.1) c'.2.2.2) (z, s.2) else (z, s.2)), fun _ drawn => ?_,
      fun H deliver x due waits e asked starts s early waiting ready => ?_⟩
    · obtain ⟨coins, -, possible⟩ := Law.mem_support_bind.1 drawn
      obtain ⟨V, mem, rfl⟩ := Law.mem_support_map.1 possible
      have steps := E.small
      have awake := hasCirc_active (n := n) (k := k) t
      have computes : HasCirc (fun y : Control n k × E.Registers => (y.1, computed coins y.1 y.2)) (2 ^ 45) := by circuit [computed]
      exact (((serves (follows V mem)).circuit (Circuit.pair (range.reacts E.toProcessor t) Circuit.snd)).circuit computes).mono
        (by rw [add_mul t]; omega)
    simp only [Law.pr_bind, Law.pr_map, computed]
    obtain rfl | later := early.eq_or_lt
    · rw [answered, ite_eq_right (c := waits = true) fun h => by have := waiting h; omega, ClassicalProcessor.run]
      refine Law.ex_congr _ fun coins => ?_
      simp only [active_now, react_now, ite_true]
      generalize E.step (s.1, coins) = z
      have same (due asked starts s) (ready : Ready deliver (κ.present x) t asked starts (Prod.snd s)) :=
        same H deliver x due (E.queries t z) (E.timeLeft t z) asked starts s Processor.timeLeft_le (query_in_time _ z)
          (ready.mono Processor.timeLeft_le)
      cases z E.session
      · rw [accessAt_comp _ _ home_injective]
        exact same _ asked starts (accessVia E.port (home _ starts) (z, s.2)) ((ready.mono t.le_succ).congr (accessVia_elsewhere _ _ (z, s.2)))
      · rw [ready.write_eq]
        exact same _ (asked + 1) _ (z, s.2) (ready.next _)
    · have later := Nat.le_of_lt_succ later
      simp only [active_later _ _ _ later (le.trans range.small), react_later _ _ _ _ _ later (le.trans range.small), Bool.false_eq_true, ite_false,
        Law.ex_const]
      exact same _ _ _ _ _ _ _ _ s later waiting ready

/-- Tests of the sessions in `J`. -/
theorem decides_tests {r : Hash → Memory k → In × (Fin n → Answer) → Bool} (h : Decides (n := n) a q g fun H _ => r H) (J : Finset (Fin n)) :
    Decides a q (g + 2 ^ 27 * J.card) fun H (keys : Keys n) m (p : In × (Fin n → Answer)) =>
      r H m (p.1, fun j => if j ∈ J then keys.answer j fun _ => true else p.2 j) := by
  induction J using Finset.induction_on with
  | empty => simpa using h
  | insert j J new ih =>
    have stores : HasCirc (fun y : (In × (Fin n → Answer)) × Answer => (y.1.1, fun i => if i = j then y.2 else y.1.2 i)) (0 + n * 0) :=
      Circuit.pair (by circuit) (Circuit.table _ (Fintype.card_fin n).le fun i => by split_ifs <;> circuit)
    refine (((ih.circuit stores).test j).mono (by rw [Finset.card_insert_of_notMem new]; omega)).congr fun H keys m p =>
      congrArg (r H m ⟨_, ·⟩) (funext fun i => ?_)
    by_cases e : i = j <;> simp [e, new, answer_after]

/-- **A classical processor is a random machine** with as many accesses as it has steps. The number `s` bounds all that is done only once. -/
theorem Keeper.unroll_classical (range : InRange n k T) (short : len Shown ≤ 2 ^ 64) (E : ClassicalProcessor k (Shown × Option Key))
    (κ : Keeper n k E.cells k' X β) (serves : κ.Answers E.port cost) (loads : κ.Loads s) (large : n * 2 ^ 81 ≤ s) :
    ∃ μ : Law (ClassicalMachine k' (Fin n → Shown) n),
      (∀ M ∈ μ.support, M.table = κ.table E.table ∧
        M.Bounded T (T / 2 ^ 10) (T * cost + 2 ^ 69 * T + 3 * s) (T * cost + 2 ^ 69 * T + 3 * s)) ∧
      ∀ H x keys deliver, Delivers T (fun j => E.format (x j, keys j true)) deliver → κ.Holds (fun j => E.format (x j, keys j true)) →
        E.run H deliver T 0 (fun _ => false, E.table) = μ.ex (·.strategy H x keys) := by
  obtain ⟨μ, follows, same⟩ := classical_ticks range E serves T le_rfl
  choose! r decides computes using follows
  have machines (V) (mem : V ∈ μ.support) := ((decides_tests (((decides V mem).circuit
    (Circuit.pair (Circuit.const ((false, lowDigits 140 T, false, fun _ => none), fun _ => false)) (loads E.table))).circuit
    (hasCirc_formats E.toProcessor)) .univ).circuit (Circuit.pair Circuit.input (Circuit.const fun _ _ => false))).machine (κ.table E.table)
  have : Nonempty (ClassicalMachine k' (Fin n → Shown) n) := ⟨⟨⟨1, fun _ => none, [], 0⟩, κ.table E.table⟩⟩
  choose! M table bounded behaves using machines
  refine ⟨μ.map M, fun _ possible => ?_, fun H x keys deliver delivers holds => ?_⟩
  · obtain ⟨V, mem, rfl⟩ := Law.mem_support_map.1 possible
    obtain ⟨accesses, queries, size⟩ := bounded V mem
    rw [len_fun, Finset.card_univ, Fintype.card_fin] at size
    have := And.intro range.pos (Nat.mul_le_mul_left n short)
    exact ⟨table V mem, accesses, queries, by omega⟩
  have := same H deliver _ false false T 0 _ (fun _ => false, Sum.elim E.table _) le_rfl nofun (delivers.ready holds E.table)
  rw [home_none, Law.pr_eq] at this
  rw [Law.ex_map]
  refine this.symm.trans (Law.ex_congr_support _ fun V mem => ?_)
  simp only [behaves V mem, ← computes V mem, κ.memory_start, Finset.mem_univ, ite_true, keyOf_answer]

end EKEX.Unrolling
