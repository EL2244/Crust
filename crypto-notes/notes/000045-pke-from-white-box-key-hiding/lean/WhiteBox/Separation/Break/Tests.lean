import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Basic
import WhiteBox.Protocols.Basic

/-!
# No key can steer an encryption toward a hidden point (Lemma 8.4)

A test encrypts a uniform input by hand, checks that each round can be undone, and compares the result with the program. As
long as the checks pass, distinct inputs stay distinct. So under every key, each round is evaluated on inputs that are
spread out.
-/

noncomputable section
namespace WhiteBox.Break
open Complexity Cryptography QueryAlg

/-- An instance has oracle algorithms for the rounds, for their inverses and for the program. They need not compute
permutations. -/
structure Instance (p : Params) (Q R : Type) where
  (round inverse : Fin (p.L + 1) → Block p → QueryAlg Q R (Block p))
  program : Block p → QueryAlg Q R (Block p)

/-- A round, or `none` for the program, with an input for it. -/
abbrev Probe (p : Params) : Type := Option (Fin (p.L + 1)) × Block p

namespace Instance
variable {p : Params} {Q R : Type} (I : Instance p Q R)

/-- The circuits `D_ℓ` of the paper. A round gives a result only if the inverse takes it back to the input. -/
def probe : Probe p → QueryAlg Q R (Option (Block p))
  | (some ℓ, y) => (I.round ℓ y).bind fun x => (I.inverse ℓ x).map fun y' => if y' = y then some x else none
  | (none, v) => (I.program v).map some

/-- The encryption as far as a given round. It returns the addresses so far and the state, unless a check fails. -/
def walk (T : Tables p) (v : Block p) : Fin (p.L + 1) → QueryAlg Q R (Option (Addresses p × Block p)) :=
  Fin.induction ((I.probe (some 0, v)).map (Option.map (0, ·))) fun ℓ before => before.bind fun
    | none => ret none
    | some (c, x) => (I.probe (some ℓ.succ, lookup T ℓ x)).map (Option.map (Function.update c ℓ (addr x), ·))

/-- The test of the key `k` on the input `v`. It returns the access pattern if all checks pass and the program is right. -/
def test (k : Key p) (v : Block p) : QueryAlg Q R (Option (Addresses p)) :=
  (I.walk k.1 v (Fin.last p.L)).bind fun byHand => (I.probe (none, v)).map fun w =>
    byHand.bind fun r => if w = some (whiten k.2 r.2) then some r.1 else none

/-! ## What a test returns -/

variable (O : Q → R)

def rounds : Rounds p := fun ℓ y => (I.round ℓ y).run O

def inverses : Rounds p := fun ℓ x => (I.inverse ℓ x).run O

/-- The check after round `ℓ` passes. -/
def Checks (T : Tables p) (v : Block p) (ℓ : Fin (p.L + 1)) : Prop :=
  I.inverses O ℓ (state (I.rounds O) T v ℓ) = roundInput (I.rounds O) T v ℓ

/-- The first `n` checks pass. -/
def Reaches (T : Tables p) (v : Block p) (n : ℕ) : Prop := ∀ ℓ : Fin (p.L + 1), ℓ.val < n → I.Checks O T v ℓ

/-- All checks pass, and the program is right. -/
def Passes (k : Key p) (v : Block p) : Prop := (∀ ℓ, I.Checks O k.1 v ℓ) ∧ (I.program v).run O = encrypt (I.rounds O) k v

variable {I O} {T : Tables p} {k : Key p} {v : Block p}

theorem reaches_succ (ℓ : Fin (p.L + 1)) : I.Reaches O T v (ℓ + 1) ↔ I.Reaches O T v ℓ ∧ I.Checks O T v ℓ := by
  simp only [Reaches, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, Fin.val_inj, forall_eq]

open Classical in
theorem run_probe (ℓ : Fin (p.L + 1)) : (I.probe (some ℓ, roundInput (I.rounds O) T v ℓ)).run O =
    if I.Checks O T v ℓ then some (state (I.rounds O) T v ℓ) else none := by
  simp only [probe, run_bind, run_map]
  exact if_congr (by rw [Checks, state_eq]; rfl) (by rw [state_eq]; rfl) rfl

open Classical in
theorem run_walk (ℓ : Fin (p.L + 1)) : (I.walk T v ℓ).run O = if I.Reaches O T v (ℓ + 1) then
    some (first ℓ (accessPattern (I.rounds O) T v), state (I.rounds O) T v ℓ) else none := by
  induction ℓ using Fin.induction with
  | zero =>
    have start : I.Reaches O T v (0 : Fin (p.L + 1)) := nofun
    have probe := run_probe (I := I) (O := O) (T := T) (v := v) 0
    rw [roundInput, Fin.cases_zero] at probe
    simp only [walk, Fin.induction_zero, run_map, probe, reaches_succ, start, true_and]
    split_ifs <;> rfl
  | succ ℓ ih =>
    have probe := run_probe (I := I) (O := O) (T := T) (v := v) ℓ.succ
    rw [roundInput, Fin.cases_succ] at probe
    have addresses (c : Addresses p) : Function.update (first ℓ c) ℓ (c ℓ) = first (ℓ + 1) c := funext₂ fun i j => by
      by_cases h : i = ℓ
      · simp [h, first]
      · simp only [Function.update_of_ne h, first, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, h, or_false]
    rw [walk, Fin.induction_succ, ← walk, run_bind, ih]
    simp only [reaches_succ ℓ.succ]
    by_cases reaches : I.Reaches O T v (ℓ + 1) <;> by_cases checks : I.Checks O T v ℓ.succ <;>
      simp [reaches, checks, probe, ← addresses, accessPattern]

open Classical in
theorem run_test : (I.test k v).run O = if I.Passes O k v then some (accessPattern (I.rounds O) k.1 v) else none := by
  have all : I.Reaches O k.1 v (p.L + 1) ↔ ∀ ℓ, I.Checks O k.1 v ℓ := forall_congr' fun ℓ => imp_iff_right ℓ.2
  by_cases checks : ∀ ℓ, I.Checks O k.1 v ℓ <;>
    simp [test, run_walk, probe, Passes, all, checks, first_of_le, encrypt]

/-! ## What a test asks -/

/-- Every query is asked by a round that the test reaches. -/
theorem mem_asked_walk {q : Q} {ℓ : Fin (p.L + 1)} (h : q ∈ (I.walk T v ℓ).asked O) :
    ∃ i : Fin (p.L + 1), I.Reaches O T v i ∧ q ∈ (I.probe (some i, roundInput (I.rounds O) T v i)).asked O := by
  induction ℓ using Fin.induction with
  | zero => exact ⟨0, nofun, by simpa [walk, roundInput] using h⟩
  | succ ℓ ih =>
    rw [walk, Fin.induction_succ, ← walk, asked_bind, List.mem_append, run_walk] at h
    refine h.elim ih fun h => ?_
    split_ifs at h with reaches
    · exact ⟨ℓ.succ, reaches, by rwa [asked_map] at h⟩
    · nomatch h

/-- Distinct inputs that reach a round are still distinct there. -/
theorem eq_of_roundInput_eq {v' : Block p} {ℓ : Fin (p.L + 1)} (h : I.Reaches O T v ℓ) (h' : I.Reaches O T v' ℓ)
    (same : roundInput (I.rounds O) T v ℓ = roundInput (I.rounds O) T v' ℓ) : v = v' := by
  induction ℓ using Fin.induction with
  | zero => exact same
  | succ ℓ ih =>
    obtain ⟨h, check⟩ := (reaches_succ ℓ.castSucc).1 h
    obtain ⟨h', check'⟩ := (reaches_succ ℓ.castSucc).1 h'
    exact ih h h' (by rw [← check, ← check', (lookup_bijective T ℓ).1 same])

/-- **Lemma 8.4.** The test evaluates a round on an element of `S` no more often than a uniform input lies in `S`. -/
theorem inputs_are_spread (I : Instance p Q R) (O : Q → R) (T : Tables p) (ℓ : Fin (p.L + 1)) (S : Block p → Prop) :
    ((unif (Block p)).pr fun v => I.Reaches O T v ℓ ∧ S (roundInput (I.rounds O) T v ℓ)) ≤ (unif (Block p)).pr S := by
  rw [pr_unif', pr_unif']
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.card_le_card_of_injective (fun v => ⟨_, v.2.2⟩) ?_))
    (Nat.cast_nonneg _)
  exact fun v v' same => Subtype.ext (eq_of_roundInput_eq v.2.1 v'.2.1 (congrArg Subtype.val same))

/-- So whatever a random probe rarely asks, a test rarely asks under any key. -/
theorem pr_test_asks_le (I : Instance p Q R) (O : Q → R) (k : Key p) (B : Q → Prop) :
    ((unif (Block p)).pr fun v => ∃ q ∈ (I.test k v).asked O, B q) ≤
      (p.L + 2) * (unif (Probe p)).pr fun z => ∃ q ∈ (I.probe z).asked O, B q := by
  let Asks (z : Probe p) : Prop := ∃ q ∈ (I.probe z).asked O, B q
  have total : (p.L + 2) * (unif (Probe p)).pr Asks = ∑ ℓ, (unif (Block p)).pr fun y => Asks (ℓ, y) := by
    rw [sum_eq_card_mul_ex_unif, pr_unif_prod, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  rw [total, Fintype.sum_option]
  refine (Law.pr_le_add _ (F := fun v => Asks (none, v))
    (G := fun v => ∃ ℓ : Fin (p.L + 1), I.Reaches O k.1 v ℓ ∧ Asks (some ℓ, roundInput (I.rounds O) k.1 v ℓ)) ?_).trans
    (add_le_add le_rfl ((Law.pr_exists_le _ _).trans
      (Finset.sum_le_sum fun ℓ _ => I.inputs_are_spread O k.1 ℓ fun y => Asks (some ℓ, y))))
  rintro v ⟨q, asked, bad⟩
  rw [test, asked_bind, asked_map, List.mem_append] at asked
  exact asked.symm.imp (fun h => ⟨q, h, bad⟩) fun h => (mem_asked_walk h).imp fun _ h => ⟨h.1, q, h.2, bad⟩

/-! ## What a test costs -/

variable {cost : Q → ℕ} {w : ℕ}

theorem costsAtMost_walk (cheap : ∀ z, (I.probe z).CostsAtMost cost w) (ℓ : Fin (p.L + 1)) :
    (I.walk T v ℓ).CostsAtMost cost ((ℓ + 1) * w) := by
  induction ℓ using Fin.induction with
  | zero => exact ((cheap _).map _).mono (by simp)
  | succ ℓ ih =>
    rw [walk, Fin.induction_succ, Nat.succ_mul]
    refine ih.bind ?_
    rintro (_ | _)
    exacts [trivial, (cheap _).map _]

theorem costsAtMost_test (cheap : ∀ z, (I.probe z).CostsAtMost cost w) : (I.test k v).CostsAtMost cost ((p.L + 2) * w) :=
  ((costsAtMost_walk cheap _).bind fun _ => (cheap _).map _).mono (Nat.succ_mul ..).ge

end Instance
end WhiteBox.Break
