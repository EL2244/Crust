import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings
import Foundations.Machines

/-! # One machine for a family of maps

Theorem 29.11 gives its machines only the numbers of an index and the argument, whereas a polynomial-time family is also
given 2^n in unary. The machine can recover n from the length of the argument. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- A list of numbers as the machines read it: each is written in unary and followed by a 0. -/
def unaryNumbers (l : List ℕ) : List Bool := l.flatMap fun k => List.replicate k true ++ [false]

theorem unaryNumbers_cons (k : ℕ) (l : List ℕ) (r : List Bool) :
    unaryNumbers (k :: l) ++ r = List.replicate k true ++ false :: (unaryNumbers l ++ r) := by
  simp [unaryNumbers]

/-- A fixed number of unary numbers can be read off the front of a string in polynomial time. -/
theorem ptime_parse_unaryNumbers {α : Type} {e : α → Unif.Tree} (k : ℕ) :
    ∀ {l : α → List ℕ} {r : α → List Bool}, (∀ a, (l a).length = k) →
    PTime e (fun a => unaryNumbers (l a) ++ r a) → PTime e l ∧ PTime e r := by
  induction k with
  | zero =>
    intro l r len h
    have nil (a) : l a = [] := List.eq_nil_of_length_eq_zero (len a)
    exact ⟨PTime.nil.congr nil, h.congr fun a => by rw [nil]; rfl⟩
  | succ k ih =>
    intro l r len h
    choose x t eq using fun a => List.exists_cons_of_length_eq_add_one (len a)
    have hx : PTime e x := (PTime.idxOf (.const false) h).congr fun a => by
      rw [eq, unaryNumbers_cons]; exact (Crypto.idxOf_levelInput ..).symm
    have rest : PTime e fun a => unaryNumbers (t a) ++ r a := (hx.succ.drop h).congr fun a => by
      rw [eq, unaryNumbers_cons]; exact (Crypto.drop_levelInput ..).symm
    obtain ⟨ht, hr⟩ := ih (fun a => by have := len a; rw [eq] at this; exact Nat.succ.inj this) rest
    exact ⟨(hx.cons ht).congr eq, hr⟩

theorem length_unaryNumbers_le {B : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → (unaryNumbers l).length ≤ l.length * (B + 1)
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    have a := length_unaryNumbers_le l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have b := h x (List.mem_cons_self ..)
    have c := congrArg List.length (unaryNumbers_cons x l [])
    simp only [List.append_nil, List.length_append, List.length_replicate, List.length_cons] at c ⊢
    rw [add_mul]
    omega

/-- A polynomial-time family of maps whose arguments have between 2^(a₀ n) and 2^(a₀ (n + 1)) bits is computed by one
machine in 2^O(n) steps. -/
theorem runs_of_ptime {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n a b : ι → ℕ} {k a₀ : ℕ}
    {f : ∀ i, V (a i) → V (b i)} (a0 : 0 < a₀)
    (small : ∀ i, Ok i → 0 < n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i)
    (long : ∀ i, Ok i → 2 ^ (a₀ * n i) ≤ a i ∧ a i < 2 ^ (a₀ * (n i + 1))) (hb : PTime (inp Ok args n) fun i => b i.1)
    (h : PTime (ext (inp Ok args n) fun i => V (a i.1)) fun p => f p.1.1 p.2) :
    Generic.Runs Ok args n (a := a) (b := b) f := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- From the input s of the machine, compute the numbers, then n, and so the code of the index and the argument.
  let s (p : Σ i : {i // Ok i}, V (a i.1)) : List Bool :=
    unaryNumbers (args p.1.1) ++ Crypto.Complexity.bitList (Notions.toVec p.2)
  have input : PTime (fun p => .ofBits (s p)) s := PTree.self
  obtain ⟨hargs, rest⟩ := ptime_parse_unaryNumbers k (fun p => (small _ p.1.2).2.1) input
  have ha : PTime (fun p => .ofBits (s p)) fun p => a p.1.1 :=
    rest.length.congr fun p => (Crypto.Complexity.length_bitList _).symm
  have hn : PTime (fun p => .ofBits (s p)) fun p => n p.1.1 := (ha.log2.divNat (.const a₀)).congr fun p => by
    obtain ⟨lo, hi⟩ := long _ p.1.2
    have pos : a p.1.1 ≠ 0 := ((Nat.two_pow_pos _).trans_le lo).ne'
    exact (Nat.div_eq_of_lt_le ((mul_comm ..).trans_le ((Nat.le_log2 pos).2 lo))
      (((Nat.log2_lt pos).2 hi).trans_eq (mul_comm ..))).symm
  have two : PTime (fun p => .ofBits (s p)) fun p => 2 ^ n p.1.1 :=
    .powNat (.const 2) hn (ha.pbound.of_le fun p => (pow (Nat.le_mul_of_pos_left _ a0)).trans (long _ p.1.2).1)
  have tree : PTree (fun p => .ofBits (s p)) fun p => inp Ok args n p.1 := hargs.pair two
  have arg : PTime (fun p => .ofBits (s p)) fun p => p.2 := (ha.ofString rest).congr fun p => (ofString_bitList _).symm
  -- So some machine A computes f in time polynomial in the length of s.
  obtain ⟨A, time, bd, run⟩ := PTree.tm2PolyOn ((hb.pull _ tree).bitList_toVec
    (h.substAlong (f := fun (i : {i // Ok i}) (x : V (a i.1)) => f i.1 x) _ tree arg))
  obtain ⟨c, hc⟩ := bd.le_canon
  refine ⟨ThreeXors.Bridge.machine A, (k + 2 * a₀ + 3) * c + c + 1, fun i ok x => ?_⟩
  obtain ⟨g⟩ := run ⟨⟨i, ok⟩, x⟩
  obtain ⟨pos, len, le⟩ := small i ok
  -- That length is 2^O(n),
  have size : (s ⟨⟨i, ok⟩, x⟩).length ≤ 2 ^ ((k + 2 * a₀ + 3) * n i) := by
    have u := length_unaryNumbers_le _ le
    have v := (long i ok).2
    have kn : k ≤ k * n i := Nat.le_mul_of_pos_right _ pos
    have an : a₀ ≤ a₀ * n i := Nat.le_mul_of_pos_right _ pos
    have e : (k + 2 * a₀ + 3) * n i = k * n i + 2 * (a₀ * n i) + 3 * n i := by ring
    have p1 : k * (2 ^ n i + 1) ≤ 2 ^ ((k + 2 * a₀ + 3) * n i - 1) := by
      have := Nat.two_pow_pos (n i)
      refine (Nat.mul_le_mul k.lt_two_pow_self.le (show _ ≤ 2 ^ (n i + 1) by rw [pow_succ]; omega)).trans ?_
      rw [← pow_add]; exact pow (by omega)
    have p2 := pow (show a₀ * (n i + 1) ≤ (k + 2 * a₀ + 3) * n i - 1 by rw [mul_add a₀]; omega)
    have p3 := pow (show (k + 2 * a₀ + 3) * n i - 1 + 1 ≤ (k + 2 * a₀ + 3) * n i by omega)
    rw [pow_succ] at p3
    rw [len] at u
    simp only [s, List.length_append, Crypto.Complexity.length_bitList]
    omega
  -- and hence so is the number of steps.
  have steps : time (s ⟨⟨i, ok⟩, x⟩).length ≤ 2 ^ (((k + 2 * a₀ + 3) * c + c + 1) * n i) := by
    refine (hc _).trans ?_
    have p1 := pow_le_pow_mul size c
    have cn : c ≤ c * n i := Nat.le_mul_of_pos_right _ pos
    have e : ((k + 2 * a₀ + 3) * c + c + 1) * n i = (k + 2 * a₀ + 3) * n i * c + c * n i + n i := by ring
    have p2 := pow (show (k + 2 * a₀ + 3) * n i * c ≤ (k + 2 * a₀ + 3) * n i * c + c by omega)
    have p3 := pow (show c ≤ (k + 2 * a₀ + 3) * n i * c + c by omega)
    have p4 := pow (show (k + 2 * a₀ + 3) * n i * c + c + 1 ≤ ((k + 2 * a₀ + 3) * c + c + 1) * n i by omega)
    have := c.lt_two_pow_self
    rw [pow_succ] at p4
    show _ ^ c + c ≤ _
    omega
  -- Translate the run of A to the machines of the working definitions.
  have e := Crypto.Complexity.iterate_next_eq_haltList _ g steps
  have e' : (ThreeXors.Bridge.machine A).after (unaryNumbers (args i) ++ ThreeXors.str x)
        (2 ^ (((k + 2 * a₀ + 3) * c + c + 1) * n i)) =
      Turing.haltList A.tm ((ThreeXors.str (f i x)).map A.outputAlphabet.symm) := by
    rw [ThreeXors.Bridge.after_eq, ← ThreeXors.Bridge.str_eq x, ← ThreeXors.Bridge.str_eq (n := b i) (f i x)]
    exact e
  show ((ThreeXors.Bridge.machine A).after (unaryNumbers _ ++ _) _).l = none ∧
    ((ThreeXors.Bridge.machine A).after (unaryNumbers _ ++ _) _).stk _ = _
  rw [e']
  exact ⟨rfl, dite_eq_left rfl⟩

end Pke.GeneralProof
