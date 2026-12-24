import BlockCiphers.SchemeSecurity.PadsAndRows.SelectionByHiddenBits
import ThreeXors.Background.Circuits.BranchingProgramsBySquaring

/-! A circuit on tables (`Wiring`) with few layers computes sums of products of encrypted bits, called cells
(`exists_wiring_levels`). Scalar gates first decrypt the cells, evaluating the branching programs of their masks by
repeated squaring. Further gates then multiply the cells that each point selects, one factor per layer. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

open Finset Wiring

variable {X V Car R : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Car] [Bits R] (win : Car → Finset X)

/-- By repeated squaring, scalar gates recover the cells `τ` from their ciphertexts. The gates of an item then
multiply the cells selected by the point, one factor per level. The wire values depend only on `τ`. -/
theorem exists_wiring_levels {Cell N Val : Type} [Fintype Cell] [Fintype N] [Fintype Val]
    {g : Cell → R × (V → F2) → F2} {B d t : ℕ} (hg : ∀ e, HasProg (g e) B) (hd : B ≤ 2 ^ d) (pair : Cell → V × V)
    (view : Car → Fin t → (X → F2) → Val) (cell : Car → N → Fin t → Val → Cell) :
    ∃ (w : Wiring Car) (κ : R × (Cell → F2 × F2 → F2) → w.Coef X V), (∀ γ, w.rank γ < d + t) ∧
      Fintype.card w.Gate ≤ Fintype.card Cell * (d * (B + 1) ^ 3) +
        Fintype.card Car * (Fintype.card N * (t * Fintype.card Val)) ∧ IsAffine κ ∧
      ∀ ρ c (τ : Cell → F2), ∃ val, ∀ ct : Cell → F2 × F2 → F2,
        (∀ e, ct e (c (pair e).1, c (pair e).2) + g e (ρ, c) = τ e) → Wiring.Runs win (κ (ρ, ct)) c val
          fun i x => ∑ ν, ∏ j, τ (cell i ν j (view i j (zeroOn (win i) x))) := by
  classical
  choose a base step entry using fun e => exists_squaring (hg e) hd
  let w : Wiring Car :=
    { Gate := Cell × Fin d × Fin (B + 1) × Fin (B + 1) × Fin (B + 1) ⊕ Car × N × Fin t × Val
      rank := Sum.elim (·.2.1) fun γ => d + γ.2.2.1
      item := Sum.elim (fun _ => none) fun γ => some γ.1 }
  -- the product of the cells selected below level `n`, together with the test of whether the view at level `j` is `z`
  let part (τ : Cell → F2) (i ν) (n : ℕ) : Table X := fun x =>
    ∏ j : Fin t with j.1 < n, τ (cell i ν j (view i j (zeroOn (win i) x)))
  let test (i j z) : Table X := fun x => if view i j (zeroOn (win i) x) = z then 1 else 0
  let wire (ρ : R) (c : V → F2) (τ : Cell → F2) : w.Wire V → Table X
    | .inl p => fun _ => c p.1 * c p.2
    | .inr (.inl (e, n, u, m, v)) => fun _ => a e n u m (ρ, c) * a e n m v (ρ, c)
    | .inr (.inr (i, ν, j, z)) => test i j z * part τ i ν j * fun _ => τ (cell i ν j z)
  let τ (s : (R × (Cell → F2 × F2 → F2)) × (V → F2)) (e : Cell) : F2 :=
    s.1.2 e (s.2 (pair e).1, s.2 (pair e).2) + g e (s.1.1, s.2)
  let val s := wire s.1.1 s.2 (τ s)
  have input s p : val s (.inl p) = fun _ => s.2 p.1 * s.2 p.2 := rfl
  have squares (e) {r : ℕ} (n) (hn : n ≤ d) (hr : n ≤ r) (u v) :
      (fun s _ => a e n u v (s.1.1, s.2)) ∈ formed win Prod.fst val none r := by
    cases n with
    | zero =>
      exact affine_mem_formed (π := Prod.fst) input (f := fun p => a e 0 u v (p.1.1, p.2))
        ((base e u v).comp (by fun_prop))
    | succ n =>
      convert sum_mem fun m (_ : m ∈ univ) => gate_mem_formed (win := win) (π := Prod.fst) (val := val)
        (γ := .inl (e, ⟨n, hn⟩, u, m, v)) rfl (ENat.natCast_lt_natCast.2 hr) using 1
      funext s x
      simp [step, val, wire]
  have cells (e) {r : ℕ} (hr : d ≤ r) : (fun s _ => τ s e) ∈ formed win Prod.fst val none r := by
    simpa only [τ, entry, Pi.add_def] using
      add_mem (select_mem_formed input (f := fun p => p.2 e) (by fun_prop) _) (squares e d le_rfl hr ..)
  have parts (i ν) {r : ℕ∞} {T : Table X} (hT : T ∈ Bl (win i)) (n : ℕ) (hn : n ≤ t) (hr : (d + n : ℕ) ≤ r) :
      (fun s => T * part (τ s) i ν n) ∈ formed win Prod.fst val (some i) r := by
    cases n with
    | zero =>
      convert const_mem_formed (π := Prod.fst) (val := val) (i := some i) (.const T) (fun _ => hT) using 1
      funext s x
      simp [part]
    | succ n =>
      convert sum_mem fun z (_ : z ∈ univ) => mul_gate_mem_formed (π := Prod.fst) (val := val) (i := some i)
        (γ := .inr (i, ν, ⟨n, hn⟩, z)) (.const T) (fun _ => hT) rfl
        ((ENat.natCast_lt_natCast.2 (Nat.lt_succ_self _)).trans_le hr) using 1
      funext s x
      have split : (univ.filter fun j : Fin t => j.1 ≤ n) = insert ⟨n, hn⟩ (univ.filter fun j => j.1 < n) := by
        ext j
        simp [Fin.ext_iff, le_iff_eq_or_lt]
      simp [val, wire, test, part, split, mul_comm, -Fin.val_fin_lt]
  obtain ⟨κ, affine, runs⟩ := exists_coef (win := win) (π := Prod.fst)
    (out := fun s i x => ∑ ν, ∏ j, τ s (cell i ν j (view i j (zeroOn (win i) x)))) input
    (by
      rintro (⟨e, n, u, m, v⟩ | ⟨i, ν, j, z⟩)
      · exact ⟨_, squares e n n.2.le le_rfl u m, _, squares e n n.2.le le_rfl m v, fun _ => rfl⟩
      · refine ⟨_, parts i ν (T := test i j z) ?_ j j.2.le le_rfl, _, cells _ (Nat.le_add_right ..), fun _ => rfl⟩
        simpa using Bl.comp_zeroOn (W := ∅) (f := fun x => if view i j x = z then 1 else 0) (by simp) (win i))
    fun i => by
      convert sum_mem fun ν (_ : ν ∈ univ) => parts i ν one_mem_Bl t le_rfl le_top using 1
      funext s x
      simp [part]
  refine ⟨w, κ, ?_, by simp [w, pow_succ, mul_assoc], affine, fun ρ c τ' => ⟨wire ρ c τ', fun ct h => ?_⟩⟩
  · rintro (γ | γ)
    exacts [γ.2.1.2.trans_le (Nat.le_add_right ..), Nat.add_lt_add_left γ.2.2.1.2 d]
  · obtain rfl : τ ((ρ, ct), c) = τ' := funext h
    exact runs ((ρ, ct), c)

end Pke.Keys
