import CircuitMinimization.Sums.LocalSums.Planted

/-! # Shares

Shares turn one sum over D into a few sums over a smaller set Θ of positions. The algebra behind them, with multilinear polynomials and
randomized encodings of the generator, is in the project on block ciphers (Block). A block is made for a guess of the sum. If the guess is
wrong, its shares open the keys of a hidden word, and if it is right they open nothing. Here we put the blocks for both guesses side by
side, so that the sum becomes one more hidden bit. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

/-- At each position there is a share for every cell, and each share depends on a single one of the bits β. With these shares as its public
string, the instance is planted. The hidden bits select one cell at each position, and the decoder uses the shares only through a few sums,
indexed by I, of weighted bits of the selected shares. -/
structure Shares (C : Cipher) (D : Type) [Fintype D] (positions cellLength sums size : ℕ) : Type 1 where
  (X Θ I U : Type)
  [finX : Fintype X] [finΘ : Fintype Θ] [finI : Fintype I] [finU : Fintype U] [someΘ : Nonempty Θ]
  (Pub Cell : Str)
  Ω : Coins
  pub : Ω → Pub
  index : Ω → Θ × Cell → D
  share : Ω → Θ × Cell → F2 → I → U → F2
  labels : Ω → X → F2 → C.Key
  out : X
  cell : (X → F2) → Θ → Cell
  weight : (X → F2) → U → F2
  dec : Pub × (X → F2) × (I → F2) → X → C.Key
  planted : ∀ β : D → F2, IsPlanted C 6 (law fun ω => ((pub ω, fun c => share ω c (β (index ω c))), labels ω))
    (fun o x => dec (o.1, x, fun i => ∑ θ, ∑ u, weight x u * o.2 (θ, cell x θ) i u)) fun x => x out = ∑ j, β j
  few_positions : Fintype.card Θ ≤ positions
  short_cells : len Cell ≤ cellLength
  few_sums : Fintype.card I ≤ sums
  few_weights : Fintype.card U ≤ size
  few_bits : Fintype.card X ≤ size
  short : len Pub ≤ size
  cell_circuit : HasCirc cell size
  weight_circuit : HasCirc weight size
  circuit : HasCirc dec size

attribute [instance] Shares.finX Shares.finΘ Shares.finI Shares.finU Shares.someΘ

namespace Shares
variable {C : Cipher} {D : Type} [Fintype D] (B : Kdm.Block C.lam D C.S C.ε)

/-- A pair of keys for each value of each bit of the word. -/
abbrev Keys : Type := B.Lt × F2 → C.Key × C.Key

/-- The block number d, which guesses 1 + d, opens keys exactly if d is the sum. -/
theorem block_opens (β : D → F2) (d : F2) :
    ∃ (Ξ : Coins) (z : Ξ → B.Lt → F2) (N : Ξ → B.Θ × B.Fs → (B.Lt × F2) × B.En → B.U → F2),
      C.Near 3 (law fun ω => (fun c => B.N ω (1 + d) c (β (B.pt ω c)), B.V ω))
        (law fun p : Ξ × Keys B => (N p.1, fun q => if d = ∑ j, β j ∧ q.2 = z p.1 q.1 then
          B.dec q fun e => ∑ θ, ∑ u, B.basic (z p.1) u * N p.1 (θ, B.restr (z p.1) θ) (q, e) u else p.2 q)) := by
  by_cases sum : d = ∑ j, β j
  · obtain ⟨Ξ, _, _, z, N, near⟩ := B.wrong β
    refine ⟨.of Ξ, z, N, ?_⟩
    simp only [sum, true_and]
    exact near.mono le_rfl (by have := C.ε_nonneg; push_cast; linarith)
  · obtain ⟨Ξ, _, _, N, near⟩ := B.right β
    refine ⟨.of Ξ, fun _ => 0, N, ?_⟩
    simp only [sum, false_and, ite_false, (add_comm 1 d).trans (F2.add_one_eq_of_ne (Ne.symm sum))]
    exact near.mono le_rfl (by push_cast; exact le_rfl)

/-- The hidden bits are the word and, at none, the sum. The keys of the block d mask the labels of the word and the label for the sum d. -/
def masked (Y : Option B.Lt → F2 → C.Key) (V : F2 → Keys B) : F2 → Keys B :=
  fun d q => (Y (some q.1) q.2, Y none d) + V d q

def unmask (p : (F2 → Keys B) × (Option B.Lt → F2) × ((B.Lt × F2) × B.En → F2)) (l : B.Lt) : C.Key × C.Key :=
  p.1 (p.2.1 none) (l, p.2.1 (some l)) + B.dec (l, p.2.1 (some l)) fun e => p.2.2 ((l, p.2.1 (some l)), e)

def spread (pairs : B.Lt → C.Key × C.Key) : Option B.Lt → C.Key :=
  fun a => a.elim (pairs (Classical.choice B.neLt)).2 fun l => (pairs l).1

theorem both_planted (β : D → F2) :
    IsPlanted C 6 (law fun p : (Option B.Lt → F2 → C.Key) × (F2 → B.Ω) => ((masked B p.1 fun d => B.V (p.2 d),
        fun c : B.Θ × F2 × B.Fs => B.N (p.2 c.2.1) (1 + c.2.1) (c.1, c.2.2) (β (B.pt (p.2 c.2.1) (c.1, c.2.2)))), p.1))
      (fun o x => spread B (unmask B (o.1, x, fun i => ∑ θ, ∑ u,
        B.basic (fun l => x (some l)) u * o.2 (θ, x none, B.restr (fun l => x (some l)) θ) i u)))
      fun x => x none = ∑ j, β j := by
  choose Ξ z N near using block_opens B β
  generalize ∑ j, β j = w at near ⊢
  let key (d : F2) (ξ : Ξ d) (q : B.Lt × F2) : C.Key × C.Key :=
    B.dec q fun e => ∑ θ, ∑ u, B.basic (z d ξ) u * N d ξ (θ, B.restr (z d ξ) θ) (q, e) u
  refine IsPlanted.of_simulator (P := (∀ d, Ξ d) × (F2 → Keys B))
    (real := fun Y (ω : F2 → B.Ω) => (masked B Y fun d => B.V (ω d),
      fun c : B.Θ × F2 × B.Fs => B.N (ω c.2.1) (1 + c.2.1) (c.1, c.2.2) (β (B.pt (ω c.2.1) (c.1, c.2.2)))))
    (fun ρ a => a.elim w (z w (ρ.1 w)))
    (fun ρ Λ => (fun d q => if d = w ∧ q.2 = z d (ρ.1 d) q.1 then (Λ (some q.1), Λ none) + key d (ρ.1 d) q else ρ.2 d q,
      fun c => N c.2.1 (ρ.1 c.2.1) (c.1, c.2.2))) (fun _ => rfl) (fun ρ Λ => ?_) fun Y => ?_
  · refine (congrArg (spread B) (funext fun l => ?_)).trans
      (show spread B (fun l => (Λ (some l), Λ none)) = Λ from funext fun a => by cases a <;> rfl)
    exact (congrArg (· + _) (ite_eq_left ⟨rfl, rfl⟩)).trans (LinearBits.add_add_cancel_right _ (key w (ρ.1 w) (l, z w (ρ.1 w) l)))
  · have both := near_map (Cipher.Near.pi near)
      (fun T => (masked B Y fun d => (T d).2, fun c : B.Θ × F2 × B.Fs => (T c.2.1).1 (c.1, c.2.2))) (by unfold masked; fun_prop)
    refine (near_of both rfl (Eq.symm ?_)).mono (by rw [ZMod.card])
    -- The keys that stay closed are one-time pads.
    refine rearrange (fun T => (fun d => (T d).1, masked B Y fun d => (T d).2)) (fun ρ d => (ρ.1 d, masked B Y ρ.2 d))
      (fun T => Prod.ext (funext₂ fun d q => ?_) rfl)
      (fun T => funext fun d => Prod.ext rfl (funext fun q => LinearBits.add_add_cancel_left ..))
      fun ρ => Prod.ext rfl (funext₂ fun d q => LinearBits.add_add_cancel_left ..)
    by_cases opened : d = w ∧ q.2 = z d (T d).1 q.1
    · simp only [masked, ite_eq_left opened]
      obtain ⟨rfl, selected⟩ := opened
      exact congrArg (fun b => (Y (some q.1) b, Y none d) + key d (T d).1 q) selected
    · simp only [masked, ite_eq_right opened]

theorem of_block {p a e y : ℕ} (small : B.Small p (2 ^ a) e y) (hp : p ≤ y) (ha : 2 ^ a ≤ y) (ht : C.t ≤ y) :
    Nonempty (Shares C D p a (2 * e) (y ^ 4)) := by
  have hlam : C.lam ≤ y := C.lam_le.trans ht
  have large : 24 ≤ y := C.long_keys.trans hlam
  have room : 2 * (e + 1) * (Fintype.card B.U + 1) ≤ y := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans small.len_share
  have hU : Fintype.card B.U ≤ y := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans room)
  have hL : Fintype.card B.Lt ≤ y :=
    small.card_Lt.trans (le_trans (by omega) ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans room))
  have hΘ := small.card_Θ.trans hp
  have cells : len B.Fs + 1 ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 small.cells
  have hF : len B.Fs ≤ y := by have := Nat.lt_two_pow_self (n := a); omega
  have word := wires fun (x : Option B.Lt → F2) l => x (some l)
  have cell := (wires fun (q : F2 × (B.Θ → B.Fs)) θ => (q.1, q.2 θ)).comp
    ((wires fun x : Option B.Lt → F2 => x none).prodMk (B.restr_affine.hasCirc.comp word))
  have pairs := HasCirc.pi_const (f := unmask B) fun l =>
    have bit (a) := wires fun p : (F2 → Keys B) × (Option B.Lt → F2) × ((B.Lt × F2) × B.En → F2) => p.2.1 a
    (circ_choose (circ_choose (wires fun p d b => p.1 d (l, b)) (bit none)) (bit (some l))).add
      (circ_choose (HasCirc.pi_const fun b => (small.dec_circ (l, b)).comp (wires fun p e => p.2.2 ((l, b), e))) (bit (some l)))
  have spreads : IsProj (spread B) := .pi fun a => by cases a <;> simp only [spread, Option.elim] <;> fun_prop
  refine ⟨{ X := Option B.Lt, Θ := B.Θ, I := (B.Lt × F2) × B.En, U := B.U, Pub := .of (F2 → Keys B), Cell := .of (F2 × B.Fs),
            Ω := .of ((Option B.Lt → F2 → C.Key) × (F2 → B.Ω)), pub := fun ω => masked B ω.1 fun d => B.V (ω.2 d),
            index := fun ω c => B.pt (ω.2 c.2.1) (c.1, c.2.2), share := fun ω c => B.N (ω.2 c.2.1) (1 + c.2.1) (c.1, c.2.2),
            labels := fun ω => ω.1, out := none, cell := fun x θ => (x none, B.restr (fun l => x (some l)) θ),
            weight := fun x => B.basic fun l => x (some l), dec := fun p => spread B (unmask B p), planted := both_planted B,
            few_positions := small.card_Θ, short_cells := show len (F2 × B.Fs) ≤ a by count_bits; omega, few_sums := ?_,
            few_weights := by monomial_bound large, few_bits := by count_bits; monomial_bound large,
            short := show len (F2 → Keys B) ≤ _ by count_bits; monomial_bound large,
            cell_circuit := cell.mono (by count_bits; monomial_bound large),
            weight_circuit := (small.basic_circ.comp word).mono (by monomial_bound large),
            circuit := (spreads.comp_circ pairs).mono (by count_bits; monomial_bound large) }⟩
  count_bits
  rw [mul_comm _ 2, mul_assoc]
  exact Nat.mul_le_mul_left 2 small.card_enc

end Shares

end CircuitMinimization.Sums
