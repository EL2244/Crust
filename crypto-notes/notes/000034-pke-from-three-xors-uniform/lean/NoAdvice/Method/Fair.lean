import NoAdvice.Method.Hybrids
import Foundations.PolyTime.Calculus.Strings

/-! # Fair coins, and numbers of logarithmic size

The key of a pad is a string of bits, so its coins must be drawn exactly. `Fair e Ω` says that this is possible.
`LogSize e n` says that the strings of n bits can be listed, so that a function of such strings has a short table. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

/-- A family of sets of coins. -/
structure CoinSpace (α : Type) : Type 1 where
  T : α → Type
  [coded : ∀ a, Coded (T a)]
  [finite : ∀ a, Finite (T a)]
  [nonempty : ∀ a, Nonempty (T a)]
attribute [instance] CoinSpace.coded CoinSpace.finite CoinSpace.nonempty

/-- A family of index sets. -/
structure IndexSets (α : Type) : Type 1 where
  T : α → Type
  [coded : ∀ a, Coded (T a)]
  [fintype : ∀ a, Fintype (T a)]
attribute [instance] IndexSets.coded IndexSets.fintype

/-- The number n is computed, and 2^n is polynomial. The last two fields follow from the first two. -/
structure LogSize (e : α → Unif.Tree) (n : α → ℕ) : Prop where
  ptime : PTime e n
  pbound : PBound e fun a => 2 ^ n a
  two_pow : PTime e fun a => 2 ^ n a
  cube : Listed e fun a => V (n a)

namespace LogSize
variable {m n : α → ℕ}

theorem of_bound (h : PTime e n) (bd : PBound e fun a => 2 ^ n a) : LogSize e n :=
  ⟨h, bd, .powNat (.const 2) h bd, .cube h bd⟩

theorem of_two_pow (h : PTime e fun a => 2 ^ n a) : LogSize e n :=
  of_bound (h.log2.congr fun _ => Nat.log2_two_pow.symm) h.pbound

theorem pull (h : LogSize e n) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : LogSize e' fun a => n (φ a) :=
  of_two_pow (h.two_pow.pull φ hφ)

theorem const (n : ℕ) : LogSize e fun _ => n := of_two_pow (.const _)

theorem of_le (h : LogSize e n) (hm : PTime e m) (le : ∀ a, m a ≤ n a) : LogSize e m :=
  of_bound hm (h.pbound.two_pow_of_le le)

@[ptime] theorem add (hm : LogSize e m) (hn : LogSize e n) : LogSize e fun a => m a + n a :=
  of_two_pow ((hm.two_pow.mulNat hn.two_pow).congr fun _ => pow_add ..)

@[ptime] theorem const_mul (c : ℕ) (hn : LogSize e n) : LogSize e fun a => c * n a :=
  of_two_pow (hn.two_pow.two_pow_mul c)

@[ptime] theorem mul_const (hn : LogSize e n) (c : ℕ) : LogSize e fun a => n a * c := by
  simpa only [mul_comm c] using hn.const_mul c

@[ptime] theorem div_const (hn : LogSize e n) (c : ℕ) : LogSize e fun a => n a / c :=
  hn.of_le (hn.ptime.divNat (.const c)) fun _ => Nat.div_le_self ..

end LogSize

variable {Ω Ω' ι : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Coded (Ω' a)]
  [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)] [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

/-- An exactly uniform element of `Ω a` is computed from fair bits. -/
def Fair (e : α → Unif.Tree) (Ω : α → Type) [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] : Prop :=
  ∃ (I : IndexSets α) (d : ∀ a, (I.T a → F2) → Ω a), Listed e I.T ∧
    PTime (ext e fun a => I.T a → F2) (fun p => d p.1 p.2) ∧ ∀ a, law (d a) = unif (Ω a)

namespace Fair

theorem pull (h : Fair e Ω) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Fair e' fun a => Ω (φ a) :=
  let ⟨I, d, hI, hd, exact⟩ := h
  ⟨⟨fun a => I.T (φ a)⟩, fun a => d (φ a), hI.pull φ hφ,
    hd.pull (fun p : Σ a, I.T (φ a) → F2 => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => I.T a → F2), fun a => exact (φ a)⟩

theorem const : Fair e fun _ => F2 :=
  ⟨⟨fun _ => Unit⟩, fun _ y => y (), .const _, by ptime, fun _ => law_apply (K := fun _ : Unit => F2) ()⟩

@[ptime] theorem prod (h : Fair e Ω) (h' : Fair e Ω') : Fair e fun a => Ω a × Ω' a := by
  obtain ⟨I, d, hI, hd, exact⟩ := h
  obtain ⟨I', d', hI', hd', exact'⟩ := h'
  refine ⟨⟨fun a => I.T a ⊕ I'.T a⟩, fun a y => (d a fun i => y (.inl i), d' a fun i => y (.inr i)), hI.sum hI',
    by ptime, fun a => ?_⟩
  exact (law_equiv (Equiv.sumArrowEquivProdArrow (I.T a) (I'.T a) F2) fun p => (d a p.1, d' a p.2)).trans
    (law_pair_unif (exact a) fun _ => exact' a)

@[ptime] theorem arrow (hι : Listed e ι) (h : Fair e Ω) : Fair e fun a => ι a → Ω a := by
  obtain ⟨I, d, hI, hd, exact⟩ := h
  have := fun a => Fintype.ofFinite (ι a)
  refine ⟨⟨fun a => ι a × I.T a⟩, fun a y i => d a fun j => y (i, j), hι.prod hI, by ptime, fun a => ?_⟩
  exact (law_equiv (Equiv.curry (ι a) (I.T a) F2) fun y i => d a (y i)).trans (law_pi_unif fun _ => exact a)

theorem coins (h : Fair e Ω) : Coins e Ω :=
  let ⟨I, d, hI, hd, exact⟩ := h
  Coins.map (Ω := fun a => I.T a → F2) (.pi hI (.const F2)) d hd exact

theorem exists_bits (h : Fair e Ω) : ∃ (r : α → ℕ) (d : ∀ a, V (r a) → Ω a), PTime e r ∧
    PTime (ext e fun a => V (r a)) (fun p => d p.1 p.2) ∧ ∀ a, law (d a) = unif (Ω a) := by
  obtain ⟨I, d, hI, hd, exact⟩ := h
  obtain ⟨σ, hσ, -⟩ := hI.exists_equivFin
  have := hσ.unlam
  exact ⟨fun a => Fintype.card (I.T a), fun a y => d a fun i => y (σ a i), .fintypeCard hI, by ptime,
    fun a => (law_comp (law_restrict (σ a).injective) (d a)).trans (exact a)⟩

end Fair

theorem close_of_agree {Ω β : Type} [Finite Ω] [Nonempty Ω] (X Y : Ω → β) (good : Ω → Prop)
    (h : ∀ ω, good ω → X ω = Y ω) : Close ((unif Ω).pr fun ω => ¬good ω) (law X) (law Y) :=
  Close.of_bad (unif Ω) (f := fun ω => .pure (X ω)) (g := fun ω => .pure (Y ω)) fun ω ok => by rw [h ω (not_not.1 ok)]

/-- Any coins can be replaced by fair ones, at the cost of an inverse-polynomial error. -/
theorem Coins.exists_close (h : Coins e Ω) {R : α → ℕ} (hR : PTime e R) :
    ∃ (r : α → ℕ) (d : ∀ a, V (r a) → Ω a), PTime e r ∧ PTime (ext e fun a => V (r a)) (fun p => d p.1 p.2) ∧
      ∀ a, Close (1 / (R a + 1)) (law (d a)) (unif (Ω a)) := by
  classical
  obtain ⟨r, d, hr, hd, share⟩ := h.exists_bits hR
  refine ⟨r, d, hr, hd, fun a => ?_⟩
  have lower (E : Ω a → Prop) : (unif (Ω a)).pr E - 1 / (R a + 1) ≤ (law (d a)).pr E := by
    have le := share a (fun ω => if E ω then 1 else 0) fun _ => by split_ifs <;> norm_num
    rw [← Law.pr_eq, ← Law.pr_eq (E := fun y => E (d a y)), sub_mul, one_mul] at le
    exact (sub_le_sub_left (mul_le_of_le_one_right (by positivity) (Law.pr_le_one ..)) _).trans le
  intro E
  have upper := lower fun ω => ¬E ω
  rw [Law.pr_not, Law.pr_not] at upper
  exact abs_le.2 ⟨by linarith [lower E], by linarith⟩

end NoAdvice
