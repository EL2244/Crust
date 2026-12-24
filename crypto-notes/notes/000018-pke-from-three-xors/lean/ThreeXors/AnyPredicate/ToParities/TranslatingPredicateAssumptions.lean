import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.Definitions.AnyPredicate
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # Translating the assumptions on a predicate

The working definitions state the assumptions on a randomized predicate with lists and rational probabilities. They give
hardness of finding the key (`hardToFind_of_keyHidden`) and pseudorandomness (`samplesPseudorandom_of_looksUniform`) as
this folder defines them, and `fools_of_samplesPseudorandom` translates pseudorandomness of noisy parities back. For a
deterministic predicate, one-wayness makes the key hard to find, because a key that is found is a preimage (`find_inv`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)
open ThreeXors.Split
variable {u k b M S : ℕ}

/-- The rational probability over a list that has every outcome once is the uniform probability. -/
theorem cast_prob_eq_unif_pr {Ω : Type} [Fintype Ω] [Nonempty Ω] {l : List Ω} (h : ThreeXors.Full l) (E : Ω → Prop) :
    ((ThreeXors.prob l E : ℚ) : ℝ) = (unif Ω).pr E := by
  rw [← ThreeXors.Bridge.prob_eq h, Pke.prob_eq]

theorem finRange_is_full (b : ℕ) : ThreeXors.Full (List.finRange b) := ⟨List.nodup_finRange _, List.mem_finRange⟩

theorem cast_rate_eq_mean (P : V k → Fin (b + 1) → F2) (z : V k) : ((rate P z : ℚ) : ℝ) = mean P z :=
  cast_prob_eq_unif_pr (finRange_is_full (b + 1)) _

theorem rate_eq_iff_mean_eq (P : V k → Fin (b + 1) → F2) (z z' : V k) :
    rate P z = rate P z' ↔ mean P z = mean P z' := by
  rw [← cast_rate_eq_mean, ← cast_rate_eq_mean]
  exact ⟨fun h => congrArg _ h, fun h => le_antisymm ((Rat.cast_le (K := ℝ)).1 h.le) ((Rat.cast_le (K := ℝ)).1 h.ge)⟩

theorem reads_of_varies {P : V k → Fin (b + 1) → F2} (h : Varies P) : Reads P :=
  let ⟨z, z', n⟩ := h; ⟨z, z', fun e => n ((rate_eq_iff_mean_eq P z z').2 e)⟩

/-- The outcomes that the working definitions list: M tuples of positions, a key as a string of 2^u bits, and M
coins. -/
abbrev PredicateDraws (u k b M : ℕ) : Type := (Fin M → Fin k → V u) × V (2 ^ u) × (Fin M → Fin (b + 1))

/-- Matches the samples and keys of this folder with those outcomes. -/
def predicateDrawsEquiv (u k b M : ℕ) : ((Fin M → Hyperedge u k × Fin (b + 1)) × Key u) ≃ PredicateDraws u k b M :=
  ⟨fun ω => (fun i => (ω.1 i).1, fun j => ω.2 (positionEquiv u j), fun i => (ω.1 i).2),
    fun ω => (fun i => (ω.1 i, ω.2.2 i), keyOfString ω.2.1),
    fun ω => Prod.ext rfl (funext fun a => congrArg ω.2 ((positionEquiv u).apply_symm_apply a)),
    fun ω => Prod.ext rfl (Prod.ext (funext fun j => congrArg ω.2.1 ((positionEquiv u).symm_apply_apply j)) rfl)⟩

/-- An event about the samples and the key has the same probability in both descriptions. -/
theorem prob_draws_eq_pr (P : V k → Fin (b + 1) → F2) (E : View u k M → V (2 ^ u) → Prop)
    (E' : PredicateDraws u k b M → Prop) (h : ∀ ω, E' ω ↔ E (ω.1, outputs P ω.1 ω.2.1 ω.2.2) ω.2.1) :
    ((ThreeXors.prob (draws k (b + 1) u M) E' : ℚ) : ℝ) =
      (unif ((Fin M → Hyperedge u k × Fin (b + 1)) × Key u)).pr fun ω =>
        E (view P ω.2 ω.1) fun j => ω.2 (positionEquiv u j) := by
  have f1 := (((ThreeXors.full_bits u).tuples k).tuples M).pairs
    ((ThreeXors.full_bits (2 ^ u)).pairs ((finRange_is_full (b + 1)).tuples M))
  refine (cast_prob_eq_unif_pr (Ω := PredicateDraws u k b M) f1 E').trans ?_
  rw [← law_bijective (predicateDrawsEquiv u k b M).bijective, pr_law]
  refine congrArg _
    (funext fun ω => propext ((h _).trans (iff_of_eq (congrArg (fun v => E v fun j => ω.2 (positionEquiv u j)) ?_))))
  refine Prod.ext rfl (funext fun i => congrArg (fun z => P z (ω.1 i).2) (funext fun l => ?_))
  exact (bitAtBinary_eq (fun j => ω.2 (positionEquiv u j)) ((ω.1 i).1 l)).trans
    (congrArg ω.2 ((positionEquiv u).apply_symm_apply _))

/-- The same for uniform outputs. -/
theorem prob_uniform_view_eq_pr (E : View u k M → Prop) :
    ((ThreeXors.prob (ThreeXors.pairs (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits u) k) M) (ThreeXors.bits M))
       E : ℚ) : ℝ) = (unif (View u k M)).pr E :=
  cast_prob_eq_unif_pr (Ω := View u k M) ((((ThreeXors.full_bits u).tuples k).tuples M).pairs (ThreeXors.full_bits M)) E

/-- Reads the positions and the outputs from the one string of bits that an attacker gets in the working definitions. -/
def viewOfString (z : Fin M × Fin k × Fin u ⊕ Fin M → F2) : View u k M :=
  (fun i j t => z (.inl (i, j, t)), fun i => z (.inr i))

theorem isProj_viewOfString : IsProj (viewOfString (u := u) (k := k) (M := M)) := by unfold viewOfString; fun_prop

/-- Writes the positions and the outputs as that string. -/
def stringOfView (w : View u k M) : Fin M × Fin k × Fin u ⊕ Fin M → F2 := shown w.1 w.2

theorem isProj_stringOfView : IsProj (stringOfView (u := u) (k := k) (M := M)) :=
  IsProj.pi (δ := fun _ => F2) fun q => by
  rcases q with ⟨i, l, t⟩ | i
  · show IsProj fun w : View u k M => w.1 i l t
    fun_prop
  · show IsProj fun w : View u k M => w.2 i
    fun_prop

/-- The search assumption at one key length, translated. -/
theorem hardToFind_of_keyHidden (P : V k → Fin (b + 1) → F2) (e : ℕ)
    (H : ∀ C, ThreeXors.HasCircuit C S →
      ThreeXors.prob (draws k (b + 1) u M) (fun (A, x, c) => Same P (C (shown A (outputs P A x c))) x) ≤
        1 - 1 / (e : Rat)) :
    KeyHardToFind P u M S (1 - 1 / e) := fun A hA => by
  have pj : IsProj fun (x : Key u) (j : Fin (2 ^ u)) => x (positionEquiv u j) := by fun_prop
  have w := (Rat.cast_le (K := ℝ)).2 (H (fun z j => A (viewOfString z) (positionEquiv u j))
    (circ_iff.2 (pj.comp_circ (hA.comp_proj isProj_viewOfString))))
  replace w := (prob_draws_eq_pr P (fun v x => Same P (fun j => A v (positionEquiv u j)) x) _
    fun ω => Iff.rfl).symm.le.trans w
  push_cast at w
  refine le_trans (Law.pr_mono _ fun ω h => ?_) w
  rcases h with h | ⟨h, h'⟩
  · exact .inl (funext fun j => congrFun h _)
  · exact .inr ⟨fun z => (rate_eq_iff_mean_eq P _ _).2 (h z), funext fun j => congrFun h' _⟩

/-- The decision assumption at one key length, translated. It bounds the advantage in one direction only, and the other
direction costs one gate for a negation. -/
theorem samplesPseudorandom_of_looksUniform (P : V k → Fin (b + 1) → F2)
    (H : ∀ C : _ → ThreeXors.Bits Unit, ThreeXors.HasCircuit C (S + 1) →
    ThreeXors.prob (draws k (b + 1) u M) (fun (A, x, c) => C (shown A (outputs P A x c)) () = 1) -
      ThreeXors.prob (ThreeXors.pairs (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits u) k) M) (ThreeXors.bits _))
        (fun (A, y) => C (shown A y) () = 1) ≤ 3 / 4) :
    SamplesPseudorandom P u M S (3 / 4) := by
  -- The assumption bounds the advantage of every test in one direction.
  have one (D : View u k M → F2) (hD : HasCirc D (S + 1)) :
      ((unif ((Fin M → Hyperedge u k × Fin (b + 1)) × Key u)).pr fun ω => D (view P ω.2 ω.1) = 1) -
          ((unif (View u k M)).pr fun w => D w = 1) ≤ 3 / 4 := by
    have w := (Rat.cast_le (K := ℝ)).2 (H (fun z _ => D (viewOfString z))
      (circ_iff.2 ((HasCirc.pi_const (δ := fun _ : Unit => F2) fun _ => (hD.comp_proj isProj_viewOfString)).mono
        (by simp))))
    rw [Rat.cast_sub] at w
    refine le_trans ((congrArg₂ (· - ·) (prob_draws_eq_pr P (fun v _ => D v = 1) _ fun ω => Iff.rfl)
      (prob_uniform_view_eq_pr fun w => D w = 1)).symm.le.trans w) (le_of_eq ?_)
    push_cast
    rfl
  -- Apply this to the test and to its negation.
  intro D hD
  have a := one D (hD.mono (Nat.le_succ _))
  have c := one (fun w => D w + 1) (HasCirc.op (t := 0) (fun a _ => a + 1) hD (IsProj.const (0 : F2)).hasCirc)
  have n (v : F2) : (v + 1 = 1) = ¬v = 1 := by rcases F2.eq_zero_or_one v with rfl | rfl <;> decide
  simp only [n] at c
  rw [Law.pr_not, Law.pr_not] at c
  rw [pr_law, abs_le]
  constructor <;> linarith

/-- Pseudorandomness of noisy parities at one key length, translated back to the form in `ParitiesPseudorandom`. -/
theorem fools_of_samplesPseudorandom {a : ℕ} (H : SamplesPseudorandom (par k (nz a b)) u M S (1 / 4)) :
    Local.Fools (κ := Fin M × Fin k × Fin u ⊕ Fin M)
    (ThreeXors.pairs (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits u) k) M)
      (ThreeXors.pairs (ThreeXors.bits (2 ^ u)) (ThreeXors.tuples (List.finRange (b + 1)) M)))
    (fun (A, x, coin) => Sum.elim (fun (i, l, t) => A i l t) fun i =>
       (ThreeXors.sum k fun l => ThreeXors.nth x (ThreeXors.binaryValue (A i l))) + NoisyParity.flip a (coin i))
    (ThreeXors.pairs (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits u) k) M) (ThreeXors.bits _))
    (fun (A, y) => Sum.elim (fun (i, l, t) => A i l t) y) S 4 := fun C hC => by
  -- The circuit is a test on the samples, so its advantage is at most 1/4.
  have hc : HasCirc (β := F2) (fun w : View u k M => C (stringOfView w) ()) S :=
    (IsProj.apply (δ := fun _ : Unit => F2) ()).comp_circ ((circ_iff.1 hC).comp_proj isProj_stringOfView)
  have w := H _ hc
  rw [pr_law, abs_le] at w
  -- It accepts with the same probabilities in both descriptions.
  have r := prob_draws_eq_pr (M := M) (u := u) (par k (nz a b)) (fun v _ => C (stringOfView v) () = 1)
    (fun ω => C (Sum.elim (fun (i, l, t) => ω.1 i l t) fun i =>
      (ThreeXors.sum k fun l => ThreeXors.nth ω.2.1 (ThreeXors.binaryValue (ω.1 i l))) + NoisyParity.flip a (ω.2.2 i))
        () = 1) fun ω =>
    iff_of_eq (congrArg (fun y => C (shown ω.1 y) () = 1) (funext fun i =>
      congrArg (fun t : F2 => t + nz a b (ω.2.2 i))
        (sum_eq k fun l => ThreeXors.nth ω.2.1 (ThreeXors.binaryValue (ω.1 i l)))))
  have n := prob_uniform_view_eq_pr (u := u) (k := k) (M := M) fun v => C (stringOfView v) () = 1
  have q : ((1 / ((4 : ℕ) : ℚ) : ℚ) : ℝ) = 1 / 4 := by push_cast; rfl
  constructor
  · refine (Rat.cast_le (K := ℝ)).1 ?_
    rw [Rat.cast_sub, q]
    exact le_trans (le_of_eq (congrArg₂ (· - ·) r n)) w.2
  · refine (Rat.cast_le (K := ℝ)).1 ?_
    rw [Rat.cast_sub, q]
    exact le_trans (le_of_eq (congrArg₂ (· - ·) n r))
      ((show ∀ p q : ℝ, -(1 / 4) ≤ p - q → q - p ≤ 1 / 4 from fun p q h => by linarith) _ _ w.1)

/-- If the function of a deterministic predicate is hard to invert, then its key is hard to find, because a key that is
found is a preimage. -/
theorem find_inv (Q : V k → F2) (I : AnyPredicate.Inv Q u M S) :
    KeyHardToFind (fun z (_ : Fin (0 + 1)) => Q z) u M S (1 / 2) := fun A hA => by
  -- The coin has only one value, so it can be dropped.
  have w := I A hA
  let E : ((Fin M → Hyperedge u k × Fin (0 + 1)) × Key u) ≃ ((Fin M → Hyperedge u k) × Key u) :=
    ⟨fun ω => (fun i => (ω.1 i).1, ω.2), fun ω => (fun i => (ω.1 i, 0), ω.2),
      fun ω => Prod.ext (funext fun i => Prod.ext rfl (Fin.ext (by have := (ω.1 i).2.2; show 0 = _; omega))) rfl,
      fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law] at w
  refine le_trans (Law.pr_mono _ fun ω h => ?_) w
  -- The key is a preimage, and so is its complement if complementing all inputs preserves Q.
  have mn (z : V k) : mean (fun z (_ : Fin (0 + 1)) => Q z) z = if Q z = 1 then 1 else 0 := by
    unfold mean; rw [Law.pr_eq, Law.ex_const]
  rcases h with h | ⟨h, h'⟩
  · exact congrArg (fun x => AnyPredicate.labs Q x fun i => (ω.1 i).1) h
  · refine (congrArg (fun x => AnyPredicate.labs Q x fun i => (ω.1 i).1) h').trans (funext fun i => ?_)
    have t := h fun l => ω.2 ((ω.1 i).1 l)
    rw [mn, mn] at t
    show Q (fun l => ω.2 ((ω.1 i).1 l) + 1) = Q fun l => ω.2 ((ω.1 i).1 l)
    generalize Q (fun l => ω.2 ((ω.1 i).1 l) + 1) = p at t
    generalize Q (fun l => ω.2 ((ω.1 i).1 l)) = q at t
    rcases F2.eq_zero_or_one p with rfl | rfl <;> rcases F2.eq_zero_or_one q with rfl | rfl
    · rfl
    · rw [ite_eq_right (by decide), ite_eq_left rfl] at t; linarith
    · rw [ite_eq_left rfl, ite_eq_right (by decide)] at t; linarith
    · rfl

end NoisyPredicate
