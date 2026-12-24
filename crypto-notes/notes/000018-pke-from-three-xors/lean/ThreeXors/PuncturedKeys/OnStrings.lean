import Mathlib
import ThreeXors.PostQuantum.PuncturedKeys
import ThreeXors.Statements.LocalGenerators
import ThreeXors.PuncturedKeys.Simulations
import ThreeXors.Background.Translation.SumsProgramsAndCircuits

/-! # Punctured keys for schemes on strings

A scheme on strings that has punctured keys also has them in the sense of `PostQuantum/PuncturedKeys`. To separate the
attackers from the honest circuits, we first restate that definition with the notion of indistinguishability as a
parameter (`PuncturedFor`). -/

open scoped Classical

noncomputable section

namespace ThreeXors.AgainstGates
variable {p c : Nat}

/-- `HasCircuit`, written out so that it keeps its meaning when the attackers are given extra gates. -/
def IsHonest {ι κ : Type} (f : ThreeXors.Bits ι → ThreeXors.Bits κ) (S : Nat) : Prop :=
  ∃ s, s ≤ S ∧ ∃ (C : Circuit ι s) (out : κ → Wire ι s), ∀ x k, f x k = (out k).val x (C.gates x)

/-- w bounds all lengths, and the ordinary circuits for the two views and for decryption. -/
def Simulation.HasSize (σ : Simulation p c) (w : Nat) : Prop :=
  p + c + σ.coins + σ.keyLen < w ∧
    IsHonest (fun ω => (σ.real ω).flat) w ∧ IsHonest (fun ω => (σ.ideal ω).flat) w ∧ IsHonest σ.dec w

/-- In the ideal view the two ciphertexts are interchangeable, and the second is guessed from the rest with probability
at most 1/S. -/
def Simulation.IsIdeal (σ : Simulation p c) (S : Nat) : Prop :=
  (∀ E : View p σ.keyLen c → Prop,
    prob (bits _) (fun ω => E ((σ.ideal ω).1, fun m => (σ.ideal ω).2 (m + 1))) =
      prob (bits _) fun ω => E (σ.ideal ω)) ∧
  ∀ guess : _ → _ → ThreeXors.Bits (Fin c),
    prob (bits _) (fun ω => guess (σ.ideal ω).1 ((σ.ideal ω).2 0) = (σ.ideal ω).2 1) ≤ 1 / (S : Rat)

/-- A notion of indistinguishability, such as `Local.Fools` or `Fools G`. -/
abbrev Indistinguishability : Type 1 :=
  (Ω Ω' κ : Type) → List Ω → (Ω → ThreeXors.Bits κ) → List Ω' → (Ω' → ThreeXors.Bits κ) → Nat → Nat → Prop

/-- `Simulation.Good`, with the notion of indistinguishability as a parameter. -/
def Simulation.GoodFor (fools : Indistinguishability) (σ : Simulation p c) (S : Nat) : Prop :=
  (∃ w, σ.HasSize w ∧ fools _ _ _ (bits _) (fun ω => (σ.real ω).flat) (bits _) (fun ω => (σ.ideal ω).flat) (S * w) S) ∧
    σ.IsIdeal S

/-- The challengers of the real views are within distance 1/S of the true one. -/
def Plays (E : Scheme) (σ : ThreeXors.Bits (Fin E.coins) → Simulation E.keyLen E.ctLen) (S : Nat) : Prop :=
  ∀ P : Challenger E.keyLen E.ctLen → Prop, Close (prob (pairs (bits _) (bits _)) fun x => P (challenger E x.1 x.2))
    (Quantum.avg (bits _) fun ρ => prob (bits _) fun ω => P ((σ ρ).challenger ((σ ρ).real ω))) S

/-- `Punctured`, with the notion of indistinguishability as a parameter. -/
def PuncturedFor (fools : Indistinguishability) (E : Scheme) (S : Nat) : Prop :=
  ∃ σ : ThreeXors.Bits (Fin E.coins) → Simulation E.keyLen E.ctLen,
    prob (bits _) (fun ρ => ¬(σ ρ).GoodFor fools S) ≤ 1 / (S : Rat) ∧ Plays E σ S

/-- For circuits with the extra gates G, this is the original definition. -/
theorem PuncturedFor.punctured {G : ExtraGates.Gates} {E : Scheme} {S : Nat} (h : PuncturedFor (@Fools G) E S) :
    Punctured G E S := by
  obtain ⟨σ, rare, plays⟩ := h
  have same (τ : Simulation E.keyLen E.ctLen) : τ.Good G S ↔ τ.GoodFor (@Fools G) S := and_congr_left'
    (exists_congr fun _ => ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩, fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩)
  exact ⟨σ, by simp only [same]; exact rare, plays⟩

end ThreeXors.AgainstGates

namespace Pke.Cca
open ThreeXors (Scheme)
open ThreeXors.AgainstGates (PuncturedFor)

variable {n p c ω r s S w : ℕ} {ε : ℝ}

/-! ## Probabilities -/

/-- Counting in the list of all strings gives the probability under the uniform distribution. -/
theorem prob_bits (E : V n → Prop) : (ThreeXors.prob (ThreeXors.bits n) E : ℝ) = (unif (V n)).pr E :=
  (congrArg Rat.cast (ThreeXors.Bridge.prob_eq (Ω := V n) (ThreeXors.full_bits n) E).symm).trans (prob_eq E)

/-- The same for pairs of strings. -/
theorem prob_pairs (E : V n × V r → Prop) :
    (ThreeXors.prob (ThreeXors.pairs (ThreeXors.bits n) (ThreeXors.bits r)) E : ℝ) = (unif (V n × V r)).pr E :=
  (congrArg Rat.cast
    (ThreeXors.Bridge.prob_eq (Ω := V n × V r) ((ThreeXors.full_bits n).pairs (ThreeXors.full_bits r)) E).symm).trans
      (prob_eq E)

/-- The average over a list that has every element once is the uniform mean. -/
theorem avg_full {Ω : Type} [Fintype Ω] [Nonempty Ω] {l : List Ω} (full : ThreeXors.Full l) (F : Ω → ℚ) :
    (Quantum.avg l F : ℝ) = (unif Ω).ex fun x => F x := by
  classical
  have all : l.toFinset = Finset.univ := Finset.ext fun x => by simp [full.2 x]
  have sum (k : List Ω) : (((k.map F).sum : ℚ) : ℝ) = (k.map fun x => (F x : ℝ)).sum := by
    induction k with
    | nil => exact Rat.cast_zero
    | cons x k ih => rw [List.map_cons, List.sum_cons, Rat.cast_add, ih, List.map_cons, List.sum_cons]
  rw [ex_unif, Finset.expect_eq_sum_div_card, ← all, List.sum_toFinset _ full.1,
    List.toFinset_card_of_nodup full.1, ← sum]
  exact (Rat.cast_div _ _).trans (congrArg _ (Rat.cast_natCast _))

theorem prob_bits_le {E : V n → Prop} (h : (unif (V n)).pr E ≤ 1 / S) :
    ThreeXors.prob (ThreeXors.bits n) E ≤ 1 / (S : ℚ) :=
  le_of_eq_of_le (ThreeXors.Bridge.prob_eq (Ω := V n) (ThreeXors.full_bits n) E).symm (prob_le_iff.2 h)

/-- Two rational numbers are close if they are close as real numbers. -/
theorem close_of_casts {x y : ℚ} {a b : ℝ} (hx : (x : ℝ) = a) (hy : (y : ℝ) = b) (h : |a - b| ≤ 1 / S) :
    ThreeXors.Close x y S := by
  rw [ThreeXors.Bridge.close_iff, ← Rat.cast_le (K := ℝ)]
  push_cast
  rwa [hx, hy]

/-- Indistinguishability of distributions, restated for lists of outcomes. -/
theorem fools_of_indist {κ : Type} [Finite κ] {X Y : V n → κ → F2} (h : law X ≈[s, 1 / S] law Y) :
    Local.Fools (κ := κ) (ThreeXors.bits n) X (ThreeXors.bits n) Y s S := fun A small =>
  close_of_casts (prob_bits _) (prob_bits _)
    (h (fun x => A x ()) ((IsProj.apply ()).comp_circ (ThreeXors.Split.circ_iff.1 small)))

/-! ## Simulations -/

/-- The two bits (accept, message) as a string. -/
def reply (y : F2 × F2) : V (1 + 1) := Fin.append (fun _ => y.1) fun _ => y.2

/-- The same challenger, with the result of decryption written as a string. -/
def Challenger.withStringReplies (x : Challenger (V p) (V c)) : ThreeXors.AgainstGates.Challenger p c :=
  (x.1, x.2.1, fun q => reply (x.2.2 q))

/-- The same simulation, with a decryption that reads and writes one string. -/
def Simulation.toStrings (σ : Simulation (V p) (V c)) : ThreeXors.AgainstGates.Simulation p c :=
  ⟨σ.coins, σ.keyLen, σ.real, σ.ideal, fun z => reply (σ.dec (fun i => z (.inl i), fun i => z (.inr i)))⟩

/-- Writing a view as one string needs no gates. -/
theorem isProj_flatView :
    IsProj fun v : View (V p × V n) (V c) => Sum.elim (Sum.elim v.1.1 v.1.2) fun i : Fin 2 × Fin c => v.2 i.1 i.2 :=
  (IsProj.id.fst.fst.sumElim IsProj.id.fst.snd).sumElim
    (.pi fun i => (IsProj.apply i.2).comp ((IsProj.apply (show F2 from i.1)).comp IsProj.id.snd))

/-- The two definitions of a circuit without extra gates agree. -/
theorem HasGates.isHonest {ι κ : Type} [Finite ι] [Finite κ] {f : (ι → F2) → κ → F2} (h : HasGates f w) :
    ThreeXors.AgainstGates.IsHonest (ι := ι) (κ := κ) f w :=
  ThreeXors.Split.circ_iff.2 h.hasCirc

variable {σ : Simulation (V p) (V c)}

/-- On strings the size must also bound the lengths p and c of a key and a ciphertext, so it grows by the factor
p + c + 1. -/
theorem Simulation.HasSize.hasSize_toStrings (h : σ.HasSize w) : σ.toStrings.HasSize ((p + c + 1) * w) := by
  have lengths := h.lengths
  have : p + c ≤ (p + c) * w := Nat.le_mul_of_pos_right _ (by omega)
  have le : w ≤ (p + c + 1) * w := Nat.le_mul_of_pos_left w (Nat.succ_pos _)
  have split : IsProj fun z : Fin σ.keyLen ⊕ Fin c → F2 =>
      ((fun i => z (.inl i), fun i => z (.inr i)) : V σ.keyLen × V c) := by
    fun_prop
  have replies : IsProj reply := by unfold reply; fun_prop
  exact ⟨show p + c + σ.coins + σ.keyLen < _ by rw [Nat.succ_mul]; omega,
    ((h.real.rewire .id isProj_flatView).mono le).isHonest,
    ((h.ideal.rewire .id isProj_flatView).mono le).isHonest, ((h.dec.rewire split replies).mono le).isHonest⟩

/-- An ideal view is also ideal when its probabilities are found by counting. -/
theorem IsIdeal.isIdeal_toStrings (h : IsIdeal (law σ.ideal) (1 / S)) : σ.toStrings.IsIdeal S := by
  refine ⟨fun E => ?_, fun guess => prob_bits_le (h.unguessable guess)⟩
  have same := (prob_bits fun ω => E (σ.ideal ω).swap).trans
    ((congrArg (fun μ : Law _ => μ.pr E) h.interchangeable).trans (prob_bits fun ω => E (σ.ideal ω)).symm)
  exact le_antisymm (Rat.cast_le.1 same.le) (Rat.cast_le.1 same.ge)

/-- A good simulation is good on strings, for attackers that are smaller by the factor p + c + 1. -/
theorem Simulation.Good.goodFor_toStrings (h : σ.Good s ε) (room : S * (p + c + 1) ≤ s) (le : ε ≤ 1 / S) :
    σ.toStrings.GoodFor @Local.Fools S := by
  obtain ⟨⟨w, size, hidden⟩, ideal⟩ := h
  refine ⟨⟨_, size.hasSize_toStrings, fools_of_indist ((hidden.map_proj isProj_flatView).mono ?_ le)⟩,
    (ideal.mono le).isIdeal_toStrings⟩
  exact (Nat.mul_assoc ..).ge.trans (Nat.mul_le_mul_right w room)

/-- The simulation on strings plays the same challenger. -/
theorem Simulation.challenger_toStrings (σ : Simulation (V p) (V c)) (v : View (V p × V σ.keyLen) (V c)) :
    σ.toStrings.challenger v = (play σ.dec v).withStringReplies := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun (q : V c) => ?_))
  have accept (m : F2) : ThreeXors.append (a := 1) (b := 1) (fun _ => 1) (fun _ => m) = reply (1, m) :=
    ThreeXors.Bridge.append_eq _ _
  by_cases zero : q = v.2 0
  · exact (ite_eq_left zero).trans ((accept 0).trans (congrArg reply (ite_eq_left zero)).symm)
  refine (ite_eq_right zero).trans (Eq.trans ?_ (congrArg reply (ite_eq_right zero)).symm)
  by_cases one : q = v.2 1
  · exact (ite_eq_left one).trans ((accept 1).trans (congrArg reply (ite_eq_left one)).symm)
  · exact (ite_eq_right one).trans (congrArg reply (ite_eq_right one)).symm

/-! ## Schemes -/

/-- The same scheme, with the arguments of each map joined into one string. -/
def System.scheme (E : System (V ω) (V p) (V r) F2 (V c)) : Scheme :=
  ⟨ω, p, r, c, E.key, fun z : V (p + 1 + r) => E.enc (left (left z)) (right (left z) 0) (right z),
    fun z : V (ω + c) => reply (E.dec (left z) (right z))⟩

variable {E : System (V ω) (V p) (V r) F2 (V c)}

/-- Joining the arguments does not change the ciphertexts. -/
theorem System.scheme_ct (m : V 1) (ρ : V ω) (x : V r) : E.scheme.ct m ρ x = E.enc (E.key ρ) (m 0) x := by
  unfold Scheme.ct
  rw [ThreeXors.Bridge.append_fun]
  let z : V (p + 1 + r) := Fin.append (Fin.append (E.key ρ) m) x
  change E.enc (left (left z)) (right (left z) 0) (right z) = _
  simp only [z, left_append, right_append]

/-- Nor does it change decryption. -/
theorem System.scheme_dec (ρ : V ω) (q : V c) : E.scheme.dec (ThreeXors.append ρ q) = reply (E.dec ρ q) := by
  rw [ThreeXors.Bridge.append_fun]
  change reply (E.dec (left (Fin.append ρ q)) (right (Fin.append ρ q))) = _
  rw [left_append, right_append]

/-- So it preserves correctness. -/
theorem System.Correct.scheme (h : E.Correct (1 / S)) : ThreeXors.AgainstGates.Correct E.scheme S := by
  refine prob_bits_le (le_trans (Law.pr_mono _ fun ρ ⟨m, x, wrong⟩ => ⟨m 0, x, fun correct => wrong ?_⟩) h)
  refine (scheme_dec ρ _).trans
    ((congrArg (fun q => reply (E.dec ρ q)) (scheme_ct m ρ x)).trans ((congrArg reply correct).trans ?_))
  exact (congrArg (Fin.append _) (funext fun i => congrArg m (Subsingleton.elim 0 i))).trans
    (ThreeXors.Bridge.append_eq _ m).symm

/-- If the simulated challengers are close to the true one, then they are so on strings. -/
theorem plays_of_close {σ : V ω → Simulation (V p) (V c)}
    (close : Close (1 / S) (law E.challenger) ((unif (V ω)).bind fun ρ => (σ ρ).challengers)) :
    ThreeXors.AgainstGates.Plays E.scheme (fun ρ => (σ ρ).toStrings) S := by
  intro P
  have real (x : V ω × V r) : ThreeXors.AgainstGates.challenger E.scheme x.1 x.2 = (E.challenger x).withStringReplies :=
    Prod.ext rfl (Prod.ext (funext fun m => System.scheme_ct (fun _ => m) x.1 x.2) (funext (System.scheme_dec x.1)))
  refine close_of_casts ((prob_pairs _).trans ?_) ((avg_full (Ω := V ω) (ThreeXors.full_bits ω) _).trans ?_)
    (close fun x => P x.withStringReplies)
  · exact congrArg (unif (V ω × V r)).pr (funext fun x => congrArg P (real x))
  · refine congrArg (unif (V ω)).ex (funext fun ρ => (prob_bits _).trans ?_)
    exact congrArg (unif (V (σ ρ).coins)).pr (funext fun x => congrArg P ((σ ρ).challenger_toStrings _))

/-- Joining the arguments preserves punctured keys, up to the factor p + c + 1. -/
theorem System.Punctured.scheme (h : E.Punctured s ε) (room : S * (p + c + 1) ≤ s) (le : ε ≤ 1 / S) :
    PuncturedFor @Local.Fools E.scheme S := by
  obtain ⟨σ, rare, close⟩ := h
  refine ⟨fun ρ => (σ ρ).toStrings, prob_bits_le (le_trans ?_ (rare.trans le)), plays_of_close (close.mono le)⟩
  exact Law.pr_mono _ fun ρ bad (good : (σ ρ).Good s ε) => bad (good.goodFor_toStrings room le)

end Pke.Cca
