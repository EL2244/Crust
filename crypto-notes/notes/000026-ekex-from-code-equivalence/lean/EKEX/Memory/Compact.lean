import EKEX.Statements.Processors
import EKEX.Processor.Security
import EKEX.Processor.ArchiveAccess
import EKEX.Processor.PoolCircuits
import EKEX.Memory.LongSessions
import EKEX.Memory.Security

/-! # Unrolling a processor with a compact format (Lemma 22.5)

The archive has 322 GB for each of 2³² sessions, and seven times as much for each of 2²⁵ long ones. That is about 2.5 · 2⁷² bits, and the
machine visits them all in every step. The machine behaves exactly as the processor does, unless there are more long sessions than that. -/

noncomputable section
namespace EKEX.Implementation
open Complexity Finset Unrolling Pool
variable {G : EKEX.GateSet} {P : Protocol} {I : Implementation P} {b m n p L L₁ L₂ T : ℕ} {ε : ℝ}

/-- The sizes of the archive. -/
def Shelving (p L₁ L₂ : ℕ) : Prop := p = 2 ^ 25 ∧ 8 * L₁ = 322 * 10 ^ 9 ∧ L₂ = 7 * L₁

theorem exists_shelving (bits : 33 ≤ b ∧ b ≤ 202) (few : m ≤ 2 ^ 32) (room : L ≤ 2 ^ 57 + 2 ^ 10) :
    ∃ p L₁ L₂, Shelving p L₁ L₂ ∧ Sizes b m p L L₁ L₂ ∧ Fintype.card (Shelf m p L₁ L₂) ≤ 5 * 2 ^ 65 := by
  refine ⟨2 ^ 25, 40250000000, 7 * 40250000000, ⟨rfl, by norm_num, rfl⟩, ⟨bits, few, le_rfl, by omega, by norm_num⟩, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Compact sessions fit into the archive, unless too many are long. -/
theorem Compact.holds {format : I.Transcript × Option Key → Delivery L} (compact : I.Compact format) (shelving : Shelving p L₁ L₂)
    (sizes : Sizes b m p L L₁ L₂) (le : m ≤ n) {x : Fin n → I.Transcript} (few : ¬2 ^ 25 < #{j | (x j 1).isSome}) (key : Fin m → Option Key) :
    sizes.archive.keeper.Holds fun j => format (x (j.castLE le), key j) := by
  obtain ⟨_, _, _⟩ := shelving
  have written (t key) : ∃ used ≤ L₁ + L₂, (∀ i, (cellOf (format (t, key)) i).isSome ↔ i < used) ∧ (t 1 = none → used ≤ L₁) := by
    obtain ⟨used, consecutive, short⟩ := compact t key
    refine ⟨min used L, by split_ifs at short <;> omega, fun i => ?_, fun one => by rw [ite_eq_left one] at short; omega⟩
    unfold cellOf
    split_ifs with inside <;> simp [consecutive, inside]
  refine sizes.holds (fun j => (written _ _).imp fun _ h => ⟨h.1, h.2.1⟩) (le_trans ?_ (by omega : #{j | (x j 1).isSome} ≤ p))
  refine card_le_card_of_injOn (Fin.castLE le) (fun j long => ?_) (Fin.castLE_injective le).injOn
  obtain ⟨used, -, consecutive, short⟩ := written (x (j.castLE le)) (key j)
  exact mem_filter.2 ⟨mem_univ _, Option.isSome_iff_ne_none.2 fun one => not_lt.2 (short one) ((consecutive L₁).1 (mem_filter.1 long).2)⟩

theorem abs_sub_le_crowded {x : Fin n → I.Transcript} {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (same : ¬2 ^ 25 < #{j | (x j 1).isSome} → u = v) : |u - v| ≤ I.crowded x := by
  unfold crowded
  split_ifs with many
  exacts [abs_sub_le_of_nonneg_of_le hu.1 hu.2 hv.1 hv.2, by rw [same many, sub_self, abs_zero]]

variable (runs : P.runs ≤ 696) (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ 1 / 250) (admissible : I.Admissible) (bits : 33 ≤ b ∧ b ≤ 202)
  (steps : 1 ≤ T ∧ T ≤ 2 ^ 132) (sessions : 1 ≤ n ∧ n ≤ 2 ^ 32)
include runs fails admissible bits steps sessions

/-- A quantum processor is no better than a machine with 3.2 · 2⁷² gates for each step. -/
theorem Compact.quantum_advantage_le {E : QuantumProcessor G (b + 58) (I.Transcript × Option Key)} (compact : I.Compact E.format)
    (bound : ∀ m ≤ min T (2 ^ 32), ∀ M : QuantumMachine G (b + 58 + 1) (Fin m → I.Transcript) m, M.table.used ≤ E.table.used →
      M.Bounded T (T / 2 ^ 10) (25 * 2 ^ 69 * T + 6 * 2 ^ 113) (2 ^ 45 * T + 23 * 2 ^ 113) → I.advantage (M.strategy .classical) ≤ ε) :
    sessionAdvantage I (E.strategy .classical T n) ≤ ε + 1 / 2 ^ 185 := by
  have range : InRange (min T n) (b + 58) T := by constructor <;> omega
  obtain ⟨p, L₁, L₂, shelving, sizes, cells⟩ := exists_shelving bits range.few E.room
  obtain ⟨M, table, ⟨accesses, queries, gates, wires⟩, same⟩ := Keeper.unroll_quantum range (len_transcript_le I admissible) E _
    (sizes.cheap.serves E.port ((Fintype.card_fin _).trans_le E.few) range.len_control) sizes.loads
    (by have := sizes.cheap.catalogue; rw [len_prod, len_fun (ι := Pool.Shelf ..), len_fun (ι := Fin 64), len_bool, Fintype.card_fin]; omega)
  obtain ⟨-, -, -, _, ordinary⟩ := M.simulated_logged (c := 425) (by omega) (by omega) le_rfl le_rfl
  have sweeps := Nat.mul_le_mul_left T (by omega : 70 * Fintype.card (Shelf (min T n) p L₁ L₂) + 2 ^ 70 ≤ 191 * 2 ^ 66)
  have machine := bound _ (by omega) M (table ▸ sizes.archive.used_table _) ⟨accesses, queries, by omega, wires⟩
  have close := sessionAdvantage_le_add (plain := M.strategy .classical) (error := I.crowded) I runs sessions.2 (min_le_right T n) (quantum_chance E _)
    (fun H x keys => abs_sub_le_crowded (quantum_chance E _ H _) ⟨ordinary.nonneg .., ordinary.le_one ..⟩ fun few =>
      same H _ _ _ (delivers E.toProcessor fun j => (x j, keys j true)) (compact.holds shelving sizes _ few _))
    (I.ex_crowded admissible fails runs sessions.2)
  linarith only [machine, close]

/-- A classical one needs twice as many, since its gates have only two inputs. -/
theorem Compact.classical_advantage_le {E : ClassicalProcessor (b + 58) (I.Transcript × Option Key)} (compact : I.Compact E.format)
    (bound : ∀ m ≤ min T (2 ^ 32), ∀ M : ClassicalMachine (b + 58 + 1) (Fin m → I.Transcript) m, M.table.used ≤ E.table.used →
      M.Bounded T (T / 2 ^ 10) (6 * 2 ^ 72 * T + 2 ^ 115) M.wires → I.advantage M.strategy ≤ ε) :
    sessionAdvantage I (E.strategy T n) ≤ ε + 1 / 2 ^ 185 := by
  have range : InRange (min T n) (b + 58) T := by constructor <;> omega
  obtain ⟨p, L₁, L₂, shelving, sizes, cells⟩ := exists_shelving bits range.few E.room
  obtain ⟨μ, bounded, same⟩ := Keeper.unroll_classical range (len_transcript_le I admissible) E _
    (sizes.cheap.answers E.port ((Fintype.card_fin _).trans_le E.few)) sizes.loads (by omega)
  have sweeps := Nat.mul_le_mul_left T (by omega : 129 * Fintype.card (Shelf (min T n) p L₁ L₂) + 2 ^ 69 ≤ 47 * 2 ^ 69)
  have machines := advantage_mean_le (ε := ε) (plain := ClassicalMachine.strategy) I μ fun M mem =>
    have ⟨table, accesses, queries, gates, _⟩ := bounded M mem
    bound _ (by omega) M (table ▸ sizes.archive.used_table _) ⟨accesses, queries, by omega, le_rfl⟩
  have chance (H x keys) : 0 ≤ μ.ex (·.strategy H x keys) ∧ μ.ex (·.strategy H x keys) ≤ 1 :=
    ⟨μ.ex_nonneg _ fun M => let ⟨_, _, h⟩ := M.ordinary; h.nonneg .., μ.ex_le_const fun M => let ⟨_, _, h⟩ := M.ordinary; h.le_one ..⟩
  have close := sessionAdvantage_le_add (plain := fun H x keys => μ.ex (·.strategy H x keys)) (error := I.crowded) I runs sessions.2 (min_le_right T n)
    (classical_chance E) (fun H x keys => abs_sub_le_crowded (classical_chance E H _) (chance ..) fun few =>
      same H _ _ _ (delivers E.toProcessor fun j => (x j, keys j true)) (compact.holds shelving sizes _ few _))
    (I.ex_crowded admissible fails runs sessions.2)
  linarith only [machines, close]

end EKEX.Implementation
