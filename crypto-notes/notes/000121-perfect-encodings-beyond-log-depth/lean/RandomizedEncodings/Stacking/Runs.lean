import RandomizedEncodings.Stacking.Cells
import RandomizedEncodings.Stacking.Sharing

/-!
# Spreading a key over the runs (Section 8.3)

This file holds what the proofs of Propositions 8.3 and 9.1 have in common. We are given an encoder `E` of a key for `ψ`
by lookups. In each bucket, the two values of a much longer key are shared among the copies, and each copy runs `E` on
its two shares. The decoder reads the right share of an opened copy from its input string, decodes that of a closed
copy from its wanted entries, and interpolates.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

variable {b k ν : ℕ} {X Y Ω K ι ρ κ : Type} {S : Set (X → F2)} {e p T : ℕ}

/-! ## One run -/

/-- The input string of a run lists the two values of a key, and the coins. -/
abbrev Input (ι ρ : Type) : Type := F2 × ι ⊕ ρ

/-- An input string has at most two bits for each result of its run. That is why opening a run is cheap. -/
theorem card_input_le [Finite ι] [Finite ρ] {n : ℕ} (h : Nat.card ι + Nat.card ρ = n) :
    Nat.card (Input ι ρ) ≤ 2 * n := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_zmod]
  omega

/-- The run of `E` on an input string. If `flip = 1`, the two values change places. -/
def run (E : Encoder Y ι ρ κ) (ψ : Y → F2) (flip : F2) (str : Input ι ρ → F2) : Y → κ → F2 :=
  E (fun y i => str (.inl (ψ y + flip, i))) fun c => str (.inr c)

theorem mem_key (ψ : Y → F2) (values : F2 → ι → F2) : (fun y => values (ψ y)) ∈ key ι ψ :=
  fun i => comp_mem_lookup ψ (values · i)

theorem run_depth {E : Encoder Y ι ρ κ} (hE : EncoderDepth E T) {str : X → Input ι ρ → F2}
    (h : ∀ pos, HasDepth S e fun z => str z pos) (ψ : Y → F2) (flip : F2) (y : Y) (j : κ) :
    HasDepth S (e + T) fun z => run E ψ flip (str z) y j :=
  hE.apply (fun y i => h (.inl (ψ y + flip, i))) (fun c => h (.inr c)) y j

namespace Layout

variable (L : Layout b k) (sharing : Sharing L.Copy L.opened L.closed ν)

/-! ## The encoder and the decoder -/

/-- The long key has as many bits as the keys of all closed runs together. -/
abbrev Label (ν : ℕ) (Ω ι : Type) : Type := (L.Bucket Ω × Fin L.closed × Fin ν) × ι

/-- The coins of the sharing, and those of the runs. -/
abbrev Coin (ν : ℕ) (Ω ι ρ : Type) : Type :=
  (L.Bucket Ω × Fin L.opened × Fin ν) × F2 × ι ⊕ (L.Bucket Ω × L.Copy × Fin ν) × ρ

/-- The coins and the secrets of one sharing, when the long key has the two values `values 0` and `values 1`. -/
def message (values : F2 → L.Label ν Ω ι → F2) (r : L.Coin ν Ω ι ρ → F2) (β : L.Bucket Ω) (g : F2 × ι) :
    (Fin L.opened ⊕ Fin L.closed) × Fin ν → F2
  | (.inl o, l) => r (.inl ((β, o, l), g))
  | (.inr u, l) => values g.1 ((β, u, l), g.2)

/-- The input strings of all runs. -/
def strings (values : F2 → L.Label ν Ω ι → F2) (r : L.Coin ν Ω ι ρ → F2) (l : Fin ν) (β : L.Bucket Ω) (ζ : L.Copy) :
    Input ι ρ → F2
  | .inl g => sharing.share (L.message values r β g) (ζ, l)
  | .inr c => r (.inr ((β, ζ, l), c))

/-- The share of the value `t` that an opened or closed copy holds, as the decoder finds it. -/
def findShare (dec : (K × (Fin b → Ω) → F2) → ι → F2) (known : Entries b Ω K (Input ι ρ)) (x : Ω → F2) (t : F2)
    (w : L.Result ν Ω K (Input ι ρ) → F2) (β : L.Bucket Ω) (i : ι) (l : Fin ν) : Fin L.opened ⊕ Fin L.closed → F2
  | .inl o => L.openedString w l β o (.inl (t, i))
  | .inr u => dec (L.unstack known x w l β u) i

/-- The decoder, given the values `x` of the symbols and the index `t` of the value that it is meant to get. -/
def decode (dec : (K × (Fin b → Ω) → F2) → ι → F2) (known : Entries b Ω K (Input ι ρ)) (x : Ω → F2) (t : F2)
    (w : L.Result ν Ω K (Input ι ρ) → F2) : L.Label ν Ω ι → F2
  | ((β, u, l), i) => sharing.recover
    (fun g => L.findShare dec known x t w β i g.2 ((L.offset β.1).symm (g.1 - fun l => x (β.2 l)))) (.inr u, l)

/-! ## Correctness, and recovering the coins -/

section Correct

variable {ψ : Y → F2} {A : Functionality Y (K × (Fin b → Ω))} {E : Encoder Y ι ρ (K × (Fin b → Ω))}
  {dec : (K × (Fin b → Ω) → F2) → ι → F2} {entry known : Entries b Ω K (Input ι ρ)} {x : Ω → F2} {flip : F2} {y : Y}
  (hE : IsEncoding (key ι ψ) A E fun _ => dec)
  (wanted : ∀ str j, entryAt entry x str j 0 = run E ψ flip str y j)
  (unwanted : ∀ str j s, s ≠ 0 → entryAt known x str j s = entryAt entry x str j s)

include hE wanted unwanted

theorem decode_view (values : F2 → L.Label ν Ω ι → F2) (r : L.Coin ν Ω ι ρ → F2) :
    L.decode sharing dec known x (ψ y + flip) (L.view entry x (L.strings sharing values r)) = values (ψ y + flip) := by
  have found (β i l j) : L.findShare dec known x (ψ y + flip) (L.view entry x (L.strings sharing values r)) β i l j =
      L.strings sharing values r l β (L.copy x β j) (.inl (ψ y + flip, i)) := by
    obtain o | u := j
    · rfl
    · have results (strings) : L.unstack known x (L.view entry x strings) l β u =
          run E ψ flip (strings l β (L.copy x β (.inr u))) y :=
        funext fun j => (L.unstack_view unwanted strings l β u j).trans (wanted _ j)
      rw [findShare, results]
      generalize L.strings sharing values r l β _ = str
      exact congrFun (hE.correct _ (mem_key ψ fun t i => str (.inl (t + flip, i))) _ y) i
  funext ⟨⟨β, u, l⟩, i⟩
  simp only [decode, found, strings, copy, Equiv.apply_symm_apply, sub_add_cancel]
  exact congrFun (sharing.recover_share _) _

/-- The opened shares determine the coins of the sharing, and hence all shares. The coins of an opened run are among the
results, and those of a closed run are determined by its wanted entries. -/
theorem coins_determined (values : F2 → L.Label ν Ω ι → F2) {r r' : L.Coin ν Ω ι ρ → F2}
    (h : L.view entry x (L.strings sharing values r) = L.view entry x (L.strings sharing values r')) : r = r' := by
  have messages (β g) : L.message values r β g = L.message values r' β g :=
    sharing.determined (fun o => L.copy x β (.inl o))
      (fun o o' e => Sum.inl_injective ((L.offset β.1).injective (add_right_cancel e))) _ _ (fun _ _ => rfl)
      fun o l => congrFun h (.inl ((β, .inl g), l, o))
  have runs (β l c j) : r (.inr ((β, L.copy x β j, l), c)) = r' (.inr ((β, L.copy x β j, l), c)) := by
    obtain o | u := j
    · exact congrFun h (.inl ((β, .inr c), l, o))
    · have same (j) := congrArg (L.unstack known x · l β u j) h
      simp only [L.unstack_view unwanted, wanted, run, strings, messages] at same
      exact congrFun (hE.injective _ (mem_key ψ fun t i =>
        sharing.share (L.message values r' β (t + flip, i)) (L.copy x β (.inr u), l)) y _ _ (funext same)) c
  funext c
  obtain ⟨⟨β, o, l⟩, g⟩ | ⟨⟨β, ζ, l⟩, c⟩ := c
  · exact congrFun (messages β g) (.inl o, l)
  · simpa only [copy, Equiv.apply_symm_apply, sub_add_cancel] using
      runs β l c ((L.offset β.1).symm (ζ - fun l => x (β.2 l)))

end Correct

/-! ## Counting -/

/-- The number of opened runs. There are `2 ^ k - 1` times as many closed runs. -/
def openedRuns (ν : ℕ) (Ω : Type) : ℕ := L.dirs * Nat.card Ω ^ L.rest * L.opened * ν

theorem closed_eq : L.closed = (2 ^ k - 1) * L.opened := by
  have := L.opened_add_closed
  rw [Nat.sub_mul, L.opened_eq]
  omega

theorem card_label : Nat.card (L.Label ν Ω ι) = L.openedRuns ν Ω * (2 ^ k - 1) * Nat.card ι := by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, openedRuns]
  rw [L.closed_eq]
  ring

theorem card_cubes : Nat.card (K × (Position b → Ω)) = Nat.card (K × (Fin b → Ω)) * Nat.card Ω ^ L.rest := by
  rw [Nat.card_prod, Nat.card_fun, card_position, ← L.add_rest, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  ring

/-- There is one coin for each result that is added. -/
theorem card_coin [Finite Ω] [Finite K] [Finite ι] [Finite ρ]
    (h : Nat.card ι + Nat.card ρ = Nat.card (K × (Fin b → Ω))) :
    Nat.card (L.Label ν Ω ι) + Nat.card (L.Coin ν Ω ι ρ) = Nat.card (L.Result ν Ω K (Input ι ρ)) := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod (K × _), L.card_cubes, ← h]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← L.opened_add_closed]
  ring

theorem le_openedRuns [Finite Ω] [Nonempty Ω] : ν ≤ L.openedRuns ν Ω :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos L.dirs_pos (Nat.pow_pos Nat.card_pos)) L.opened_pos)

theorem openedRuns_le {n : ℕ} (hΩ : Nat.card Ω ≤ 2 ^ n) (hp : 4 * b ^ 2 ≤ p) :
    L.openedRuns (2 ^ p) Ω ≤ 2 ^ ((n + 3) * p) := by
  have hrest : L.rest ≤ p := by have := L.add_rest; omega
  have hopened : L.opened ≤ 2 ^ p := (Nat.le.intro L.opened_add_closed).trans (Nat.pow_le_pow_right two_pos hrest)
  have hsymbols := pow_le_pow hΩ Nat.one_le_two_pow hrest
  calc L.openedRuns (2 ^ p) Ω ≤ 2 ^ p * (2 ^ n) ^ p * 2 ^ p * 2 ^ p := by
        grw [openedRuns, L.dirs_le hp, hsymbols, hopened]
    _ = 2 ^ ((n + 3) * p) := by ring

theorem nonempty_sharing (hp : 4 * b ^ 2 ≤ p) : Nonempty (Sharing L.Copy L.opened L.closed (2 ^ p)) := by
  have hrest : L.rest ≤ 2 ^ p := by have := L.add_rest; have := p.lt_two_pow_self; omega
  exact Stacking.nonempty_sharing (by simp [L.opened_add_closed]) (Nat.two_pow_pos p).ne'
    (by simpa using Nat.pow_le_pow_right two_pos hrest)

/-! ## Depth -/

theorem card_shares_le (hp : 4 * b ^ 2 ≤ p) (hν : ν ≤ 2 ^ p) : 2 ^ L.rest * ν ≤ 2 ^ (2 * p) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by have := L.add_rest; omega)) hν

theorem strings_depth (hp : 4 * b ^ 2 ≤ p) (hν : ν ≤ 2 ^ p) {values : X → F2 → L.Label ν Ω ι → F2}
    {r : X → L.Coin ν Ω ι ρ → F2} (hv : ∀ t i, HasDepth S e fun z => values z t i)
    (hr : ∀ c, HasDepth S e fun z => r z c) (l : Fin ν) (β : L.Bucket Ω) (ζ : L.Copy) (pos : Input ι ρ) :
    HasDepth S (e + 2 * p) fun z => L.strings sharing (values z) (r z) l β ζ pos := by
  obtain g | c := pos
  · refine (HasMapDepth.of_linear sharing.share (by simpa [L.opened_add_closed] using L.card_shares_le hp hν)).apply
      (a := fun z => L.message (values z) (r z) β g) ?_ (ζ, l)
    rintro ⟨o | u, l⟩
    exacts [hr _, hv _ _]
  · exact (hr _).mono (by omega)

theorem decode_depth (hp : 4 * b ^ 2 ≤ p) (hν : ν ≤ 2 ^ p) {dec : (K × (Fin b → Ω) → F2) → ι → F2}
    {known : X → Entries b Ω K (Input ι ρ)} {x : X → Ω → F2} {t : X → F2} {w : X → L.Result ν Ω K (Input ι ρ) → F2}
    (hx : ∀ ω, HasDepth S e fun z => x z ω) (ht : HasDepth S e t) (hw : ∀ j, HasDepth S e fun z => w z j)
    (hdec : ∀ l β u i, HasDepth S e fun z => dec (L.unstack (known z) (x z) (w z) l β u) i) (i : L.Label ν Ω ι) :
    HasDepth S (e + 4 * p + 2) fun z => L.decode sharing dec (known z) (x z) (t z) (w z) i := by
  obtain ⟨⟨β, u, l⟩, i⟩ := i
  have found (l j) : HasDepth S (e + 2) fun z => L.findShare dec (known z) (x z) (t z) (w z) β i l j := by
    obtain o | u := j
    · exact HasDepth.select_bit (f := fun t z => L.openedString (w z) l β o (.inl (t, i))) ht fun _ => hw _
    · exact (hdec l β u i).mono (by omega)
  have sorted (g : L.Copy × Fin ν) := HasDepth.select (p := p) (address := fun z l => x z (β.2 l))
    (by rw [Nat.card_fin]; have := L.add_rest; omega) (fun _ => (hx _).mono (Nat.le_add_right e 2))
    fun τ => found g.2 ((L.offset β.1).symm (g.1 - τ))
  exact ((HasMapDepth.of_linear (k := 2 * p) sharing.recover (by simpa using L.card_shares_le hp hν)).apply sorted
    (.inr u, l)).mono (by omega)

end Layout

end RandomizedEncodings.Stacking
