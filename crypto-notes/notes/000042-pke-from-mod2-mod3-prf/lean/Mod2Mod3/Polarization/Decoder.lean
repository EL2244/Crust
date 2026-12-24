import Mod2Mod3.Polarization.Code
import Mod2Mod3.Polarization.Transform
import Shared.Complexity.Circuit.Numbers
import Shared.Cryptography.Noise.Residues
import Shared.Cryptography.Spaces

/-! # The decoder is small

The decoder outputs the more likely value of the hash. It counts exactly how many choices of corners agree with the checks
and give each value, by recursion on the steps. For M positions and J corners the counts have at most JM digits, so it can
compute with residues of polynomial length. -/

noncomputable section
namespace Mod2Mod3.Transform
open Complexity Cryptography Finset

/-- The transform with the decoder that outputs the more likely hash. -/
abbrev toCode (A : Transform) (Corner : Type) [Fintype Corner] : Code Corner where
  Pos := A.Pos
  Check := A.Check
  checks := A.checks
  hash := A.hash
  decode v := if A.count v.1 v.2 0 < A.count v.1 v.2 1 then 1 else 0

variable {Corner : Type} [Fintype Corner]

/-! ## The checks and the hash -/

theorem card_pos : ∀ path, Fintype.card (ofPath path).Pos = 2 ^ path.length
  | [] => Fintype.card_unit
  | _ :: path => by
    change Fintype.card ((ofPath path).Pos ⊕ (ofPath path).Pos) = _
    rw [Fintype.card_sum, card_pos path, List.length_cons, pow_succ, mul_two]

theorem card_check : ∀ path, Fintype.card (ofPath path).Check < 2 ^ path.length
  | [] => show Fintype.card Empty < 1 by simp
  | _ :: path => by
    have := card_check path
    change Fintype.card ((ofPath path).Check ⊕ (ofPath path).Check ⊕ Unit) < _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, List.length_cons, pow_succ]
    omega

/-- One step at most triples the size of the hash and of each check. -/
theorem hasCirc_step {A : Transform} {t : ℕ} (pos : 0 < t) (s : Step) (hash : HasCirc A.hash t)
    (checks : ∀ i, HasCirc (A.checks · i) t) :
    HasCirc (A.step s).hash (t * 3) ∧ ∀ i, HasCirc ((A.step s).checks · i) (t * 3) := by
  have left : IsProj fun (X : A.Pos ⊕ A.Pos → F2) p => X (.inl p) := by fun_prop
  have right : IsProj fun (X : A.Pos ⊕ A.Pos → F2) p => X (.inr p) := by fun_prop
  have gate (op : F2 → F2 → F2) := ((hash.comp_proj left).op op (hash.comp_proj right)).mono (t := t * 3) (by omega)
  refine ⟨gate s.keep, ?_⟩
  rintro (i | i | _)
  exacts [((checks i).comp_proj left).mono (by omega), ((checks i).comp_proj right).mono (by omega), gate s.reveal]

theorem hasCirc_ofPath : ∀ path, HasCirc (ofPath path).hash (3 ^ path.length) ∧
    ∀ i, HasCirc ((ofPath path).checks · i) (3 ^ path.length)
  | [] => ⟨(IsProj.apply (δ := fun _ => F2) ()).hasCirc, fun i => i.elim⟩
  | s :: path => hasCirc_step (Nat.pow_pos (by decide)) s (hasCirc_ofPath path).1 (hasCirc_ofPath path).2

/-! ## The counts -/

section
variable {R : Type} [CommRing R] [Bits R] {a t : ℕ}

variable (Corner R) in
/-- From the patterns and the checks, a circuit of size t computes each of the two counts as an element of the ring R. -/
def Counts (A : Transform) (t : ℕ) : Prop :=
  ∀ h, HasCirc (fun v : (A.Pos → Corner → F2) × (A.Check → F2) => (A.count v.1 v.2 h : R)) t

theorem counts_single (ring : RingCirc R a) : single.Counts Corner R (Fintype.card Corner * (len R + a)) := fun h => by
  have entry (u : Corner) : IsProj fun v : (Unit → Corner → F2) × (Empty → F2) => v.1 () u := by fun_prop
  refine (ring.sum univ fun u => (IsShift.of_F2 fun x => if x = h then 1 else 0).hasCirc.comp_proj (entry u)).congr fun v => ?_
  simp only [count_single, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- A count is a sum of four products of counts for the two halves. -/
theorem Counts.step {A : Transform} (counts : A.Counts Corner R t) (ring : RingCirc R a) (large : len R + a ≤ t) (s : Step) :
    (A.step s).Counts Corner R (32 * t) := fun h => by
  let View := (A.Pos ⊕ A.Pos → Corner → F2) × (A.Check ⊕ A.Check ⊕ Unit → F2)
  have left : IsProj fun v : View => (fun p => v.1 (.inl p), fun i => v.2 (.inl i)) := by unfold View; fun_prop
  have right : IsProj fun v : View => (fun p => v.1 (.inr p), fun i => v.2 (.inr (.inl i))) := by unfold View; fun_prop
  have revealed : IsProj fun v : View => v.2 (.inr (.inr ())) := by unfold View; fun_prop
  have term (x y : F2) := ring.mul.comp₂
    ((IsShift.of_F2 fun σ => if s.reveal x y = σ ∧ s.keep x y = h then 1 else 0).hasCirc.comp_proj revealed)
    (ring.mul.comp₂ ((counts x).comp_proj left) ((counts y).comp_proj right))
  refine ((ring.sum univ fun x => ring.sum univ (term x)).congr fun v => ?_).mono ?_
  · rw [A.count_step, Step.weight]
    push_cast
    rfl
  · rw [card_univ, ZMod.card]
    omega

theorem counts_ofPath (first : single.Counts Corner R t) (ring : RingCirc R a) (large : len R + a ≤ t) :
    ∀ path, (ofPath path).Counts Corner R (32 ^ path.length * t)
  | [] => by rwa [List.length_nil, pow_zero, one_mul]
  | s :: path => by
    rw [List.length_cons, pow_succ', mul_assoc]
    exact (counts_ofPath first ring large path).step ring (large.trans (Nat.le_mul_of_pos_left _ (by positivity))) s

end

/-! ## The decoder -/

/-- Residues are written in binary, so comparing them is cheap. -/
theorem hasCirc_val_lt (q : ℕ) [NeZero q] :
    HasCirc (fun p : ZMod q × ZMod q => if p.1.val < p.2.val then (1 : F2) else 0) (4 * Nat.clog 2 q) := by
  have digit (n i : ℕ) : ((n / 2 ^ i : ℕ) : F2) = binDigit n i := by
    rw [binDigit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with parity | parity <;> simp [parity]
  have digits : IsProj fun x : ZMod q => bin (Nat.clog 2 q) x.val := fun ⟨i, _⟩ => .inl ⟨i, funext fun x => digit x.val i⟩
  refine ((hasCirc_decide.1 (hasCirc_num_lt _)).comp_proj ((digits.comp IsProj.id.fst).prodMk (digits.comp IsProj.id.snd))).congr
    fun p => ?_
  simp only [num_bin ((ZMod.val_lt _).trans_le (Nat.le_pow_clog one_lt_two q))]

/-- For a large modulus the counts are exact, and the decoder compares them. -/
theorem Counts.hasCirc_decode {A : Transform} {q t : ℕ} [NeZero q] (counts : A.Counts Corner (ZMod q) t)
    (large : Fintype.card Corner ^ Fintype.card A.Pos < q) : HasCirc (A.toCode Corner).decode (t + t + 4 * Nat.clog 2 q) :=
  ((hasCirc_val_lt q).comp₂ (φ := fun x y : ZMod q => if x.val < y.val then 1 else 0) (counts 0) (counts 1)).congr fun v => by
    simp only [ZMod.val_cast_of_lt ((count_le ..).trans_lt large)]

/-- The code of a sequence of steps has a size that is polynomial in the numbers of positions and of corners. -/
theorem small_ofPath : ∃ c, ∀ {Corner : Type} [Fintype Corner] {N : ℕ} (path : List Step), 2 ≤ N → Fintype.card Corner ≤ N →
    2 ^ path.length ≤ N → ((ofPath path).toCode Corner).Small (N ^ c) := by
  obtain ⟨cost, polynomial, ring⟩ := ringCirc_zmod
  obtain ⟨c, size⟩ :=
    Shared.PolyBounded.exists_le_pow (f := fun N => 2 * (N ^ 5 * (N * (N ^ 3 + cost (N ^ 3)))) + 4 * N ^ 3) (by fun_prop)
  refine ⟨c, fun {Corner _ N} path two corners positions => ?_⟩
  specialize size N two
  have cube : N ^ 3 ≤ N ^ c := by omega
  have few := (card_pos path).trans_le positions
  have checks := (card_check path).le.trans positions
  have three : 3 ^ path.length ≤ N ^ 2 :=
    (Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by decide) _).trans ((pow_right_comm ..).trans_le (Nat.pow_le_pow_left positions 2))
  have calls : 32 ^ path.length ≤ N ^ 5 := (pow_right_comm 2 5 _).trans_le (Nat.pow_le_pow_left positions 5)
  have linear : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have square : N ^ 2 < N ^ 3 := Nat.pow_lt_pow_succ two
  -- The decoder counts modulo 2^(N³).
  have digits : Nat.clog 2 (2 ^ N ^ 3) = N ^ 3 := Nat.clog_pow 2 _ one_lt_two
  specialize ring (2 ^ N ^ 3)
  have counts := counts_ofPath (fun h => (counts_single ring h).mono (Nat.mul_le_mul_right _ corners)) ring
    (Nat.le_mul_of_pos_left _ (by omega)) path
  have decode := counts.hasCirc_decode <| (pow_le_two_pow_mul ..).trans_lt <|
    Nat.pow_lt_pow_right one_lt_two (((Nat.mul_le_mul corners few).trans (sq N).ge).trans_lt square)
  rw [len_zmod, digits, ← two_mul] at decode
  exact
    { card_pos := few.trans (by omega)
      card_check := checks.trans (by omega)
      checks := (HasCirc.pi_const (hasCirc_ofPath path).2).mono ((Nat.mul_le_mul checks three).trans (by rwa [← pow_succ']))
      hash := (hasCirc_ofPath path).1.mono (by omega)
      decode := decode.mono (le_trans (by gcongr) size) }

end Mod2Mod3.Transform
