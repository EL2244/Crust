import UnconditionalEncryption.Size.Netlists
import UnconditionalEncryption.Size.StandardDesign
import UnconditionalEncryption.Statements.Construction
import Shared.Complexity.PolyTime.Bridge

/-!
# The scheme has size at most `n` (Lemma 14.4)

A party reads a fraction `1 / H` of the cells, so it makes a fraction `1 / H` of the look-ups in each database, and
multiselection answers these with a constant number of gates for each bit (`Size/Cells`). Solving the puzzles costs less than
that (`Size/Execution`). So the number of gates is linear in the public key (`Size/Algorithms`), which is shorter than `n` by
any constant factor (`KeyLength`).
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter
set_option synthInstance.maxSize 2048

/-- A computed design is written down as a scheme whose number of gates is linear in the length of its public key. -/
theorem Design.Computed.exists_scheme {α : Type} {e : α → Tree} {ℓ ν : α → ℕ} {D : ∀ a, Design (ℓ a)} (h : Computed e D ν) :
    ∃ (C : ℕ) (S : ∀ a, Scheme (ℓ a)), PTime e S ∧
      ∀ a, Nonempty (Implementation (D a) (S a)) ∧ (S a).size ≤ C * (D a).work (ν a) + (D a).bits := by
  obtain ⟨C₁, gen⟩ := h.keyGeneration
  obtain ⟨C₂, enc⟩ := h.encryption
  obtain ⟨C₃, dec⟩ := h.decryption
  obtain ⟨hℓ, k, lengths, ⟨⟨H, L, m, blocks⟩, ⟨-, -, m', blocks'⟩⟩, ⟨w, v, perCell, groups, -, addresses⟩⟩ := id h
  have := Listed.cube v addresses
  have description : Listed e fun a => Idx (D a).Description := by ptime
  obtain ⟨S, written, implements⟩ := exists_implementation hℓ (.idxProd description (by ptime)) (by ptime)
    (.idxProd description (by ptime)) (by ptime) (by ptime) gen enc dec
  exact ⟨C₁ + C₂ + C₃, S, written, fun a => ⟨(implements a).1, by linarith [(implements a).2]⟩⟩

/-- A scheme that does nothing. The machine writes it when `n` and `ℓ` are out of range. -/
def Scheme.empty (ℓ : ℕ) : Scheme ℓ :=
  let zeros {ι κ : Type} : Netlist ι κ := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => .inr (.inl 0)⟩
  ⟨0, 0, 0, 0, 0, zeros, zeros, zeros⟩

theorem ptime_empty {α : Type} {e : α → Tree} {ℓ : α → ℕ} (hℓ : PTime e ℓ) : PTime e fun a => Scheme.empty (ℓ a) := by
  have zeros (ι κ : α → Type) [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)] (hκ : Listed e κ) :
      PTime e fun a => (⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => .inr (.inl 0)⟩ : Netlist (ι a) (κ a)) :=
    have none : PTime e fun a (i : Fin 0) => (i.elim0 : ι a ⊕ F2 ⊕ Fin 0) := .lam (.const _) (.elim0 (i := (·.2)))
    have out : PTime e fun a (_ : κ a) => (.inr (.inl 0) : ι a ⊕ F2 ⊕ Fin 0) := .lam hκ (PTime.const _).inr
    (PTime.const (0 : ℕ)).pair ((PTime.const (Fin.elim0 : Fin 0 → F2 → F2 → F2)).pair (none.pair (none.pair out)))
  have zero := PTime.const (e := e) (0 : ℕ)
  exact zero.pair <| zero.pair <| zero.pair <| zero.pair <| zero.pair <|
    (zeros (fun _ => Fin 0) (fun _ => Fin 0 ⊕ Fin 0) (.const _)).pair <|
      (zeros (fun a => Fin 0 ⊕ Fin (ℓ a) ⊕ Fin 0) (fun _ => Fin 0) (.const _)).pair
        (zeros (fun _ => Fin 0 ⊕ Fin 0) (fun a => Fin (ℓ a)) (.fin hℓ))

theorem maxWordLength_eq (n ℓ : ℕ) : maxWordLength n ℓ = Nat.nthRoot 400 (n / ℓ) :=
  eq_of_forall_le_iff fun p => by
    rw [le_maxWordLength_iff, Nat.le_nthRoot_iff (by norm_num), ← Nat.cast_pow, ← Nat.le_floor_iff (by positivity),
      Nat.floor_div_eq_div]

theorem regime_iff {n ℓ p : ℕ} :
    Regime n ℓ p ↔ 0 < ℓ ∧ p ^ 400 * ℓ ≤ n ∧ n < (p + 1) ^ 400 * ℓ ∧ n ≠ 0 ∧ p ^ 400 ≤ Nat.log 2 n :=
  ⟨fun h => ⟨h.pos, h.le, h.lt, ((Nat.two_pow_pos _).trans_le h.two_pow_le).ne', Nat.le_log_of_pow_le one_lt_two h.two_pow_le⟩,
    fun ⟨pos, le, lt, ne, log⟩ => ⟨pos, le, lt, Nat.pow_le_of_le_log ne log⟩⟩

/-- **Lemma 14.4.** -/
theorem construction_is_small : ConstructionIsSmall := by
  classical
  obtain ⟨c₀, p₀, design⟩ := exists_design
  let InRange (a : ℕ × ℕ) : Prop := Regime a.1 a.2 (maxWordLength a.1 a.2) ∧ p₀ ≤ maxWordLength a.1 a.2
  have hn : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hℓ : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  have hp : PTime enc fun a : ℕ × ℕ => maxWordLength a.1 a.2 := ((hn.divNat hℓ).nthRoot 400).congr fun _ => maxWordLength_eq _ _
  have decided : PDec enc InRange := by
    have := hp.powConst 400
    have := hp.succ.powConst 400
    simp only [InRange, regime_iff]
    ptime
  -- In range, choose the design and write down its circuits.
  obtain ⟨D, std, computed⟩ := design _ (sub enc InRange) _ _ _ hn.restrict hℓ.restrict hp.restrict fun a => a.2
  obtain ⟨C, S, written, implements⟩ := computed.exists_scheme
  let scheme (n ℓ : ℕ) : Scheme ℓ := if h : InRange (n, ℓ) then S ⟨(n, ℓ), h⟩ else .empty ℓ
  let K := C + (2 * extraAddressBits c₀ + 18)
  have small : ForLargeRatios fun n ℓ =>
      (scheme n ℓ).IsStandard c₀ n ∧ (scheme n ℓ).size ≤ n ∧ (scheme n ℓ).size ≤ 2 * K * (scheme n ℓ).pkLength := by
    have large := ForLargeRatios.of_eventually (Q := fun n ℓ p => Regime n ℓ p ∧ p₀ ≤ p) <|
      (eventually_ge_atTop p₀).mono fun p large n ℓ regime => ⟨regime, large⟩
    refine (large.and <| .and (.of_eventually (eventually_bits_le_lookups c₀)) <|
      .and (.of_eventually (eventually_lookups_le c₀ K)) (.of_eventually (eventually_lookups_le_key c₀))).mono
        fun n ℓ ⟨range, bits, le_n, le_key⟩ => ?_
    simp only [scheme, dite_eq_left (show InRange (n, ℓ) from range)]
    obtain ⟨⟨I⟩, size_le⟩ := implements ⟨(n, ℓ), range⟩
    have standard := std ⟨(n, ℓ), range⟩
    rw [Design.work] at size_le
    rw [I.pkLength_eq]
    replace le_key := Nat.mul_le_mul_left K (le_key _ standard)
    unfold K at le_n le_key ⊢
    exact ⟨⟨_, standard, ⟨I⟩⟩, by linarith only [size_le, bits _ standard, le_n _ standard],
      by linarith only [size_le, bits _ standard, le_key]⟩
  exact ⟨scheme, ⟨c₀, small.mono fun _ _ => And.left⟩,
    (PTime.dite (f := fun a h => S ⟨a, h⟩) (g := fun a _ => Scheme.empty a.2) decided written (ptime_empty hℓ.restrict)).polyTime,
    2 * K, small.mono fun _ _ ⟨⟨_, _, ⟨I⟩⟩, le_n, le_key⟩ => ⟨le_n, le_key, I.perfectlyCorrect⟩⟩

end UnconditionalEncryption
