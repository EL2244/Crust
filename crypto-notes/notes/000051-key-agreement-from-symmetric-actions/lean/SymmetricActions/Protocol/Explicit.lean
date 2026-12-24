import SymmetricActions.Protocol.Time
import SymmetricActions.Protocol.Compile
import SymmetricActions.Protocol.Coefficients
import SymmetricActions.Protocol.Soundness

/-! # An explicit derivation gives an explicit program

The parties write down the lines of the derivation, find the coefficients of each step by Gaussian elimination, and lay out the
gadgets. All the derivations of a list get the same variables and the same length, so that they can be run side by side. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity
set_option synthInstance.maxSize 2000

instance {n : ℕ} {V : Type} [Finite V] [Coded V] : Coded (Variables n V) :=
  .comap (fun vars : Variables n V => (vars.claim, vars.secret)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

variable {α : Type} {e : α → Tree} {n : α → ℕ}

section
variable {V : α → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [∀ a, Coded (V a)] {vars : ∀ a, Variables (n a) (V a)}
  {E E' : ∀ a, List (List (V a))} {M : ∀ a, V a × Term (n a) (V a) → F2} {l : ∀ a, List (Term (n a) (V a))}
  (hn : PTime e n) (hV : Listed e V) (hvars : PTime e vars) (hE : PTime e E)
include hn hV hvars hE

@[ptime] theorem ptime_square : PTime e fun a => (vars a).square (E a) := by
  unfold Variables.square; polytime

@[ptime] theorem ptime_pending (hl : PTime e l) : PTime e fun a => (vars a).pending (E a) (l a) := by
  unfold Variables.pending lineOf; polytime

@[ptime] theorem ptime_products : PTime e fun a => (vars a).products (E a) := by
  unfold Variables.products lineOf; polytime

@[ptime] theorem ptime_collect (hl : PTime e l) : PTime e fun a => (vars a).collect (E a) (l a) := by
  unfold Variables.collect; polytime

@[ptime] theorem ptime_weigh (hE' : PTime e E') (hM : PTime e M) : PTime e fun a => (vars a).weigh (E a) (E' a) (M a) := by
  unfold Variables.weigh; polytime

@[ptime] theorem ptime_stage {t : α → ℕ} (hE' : PTime e E') (hM : PTime e M) (ht : PTime e t) :
    PTime e fun a => (vars a).stage (E a) (E' a) (M a) (t a) := by
  unfold Variables.stage; polytime

/-- If a step has coefficients, then the parties find some. -/
theorem exists_ptime_justifies (hE' : PTime e E') (h : ∀ a, ∃ M, (vars a).Justifies (E a) (E' a) M) :
    ∃ M : ∀ a, V a × Term (n a) (V a) → F2, PTime e M ∧ ∀ a, (vars a).Justifies (E a) (E' a) (M a) := by
  simp only [Variables.justifies_iff] at h ⊢
  exact exists_ptime_preimage (f := fun a => (vars a).leftSide (E a) (E' a)) (by polytime) (by polytime)
    (by unfold Variables.rightSide; polytime) (fun a => (vars a).leftSide_add _ _) h

end

theorem satisfiedBy_premise {n : ℕ} {S : Finset (Var n)} {A : ℕ → Formula n} (sub : ∀ q ∈ A 0, ∀ v ∈ q, v ∈ S)
    {Λ : Claim n → Prop} (h : (A 0).SatisfiedBy Λ) (M length result) :
    ((variablesOf S).compile (fun i => equationsOf S (A i)) M length result).premise.SatisfiedBy Λ := by
  obtain ⟨c, solves, secret, support⟩ := satisfiedBy_iff.1 h
  refine Variables.satisfiedBy_premise_compile _ _ _ _ _ ((solves_equationsOf sub c).2 solves) secret ?_
  rintro ⟨⟨t, _ | ρ⟩, _⟩ ne
  exacts [.inl rfl, .inr (support t ρ ne)]

theorem satisfiedBy_of_solves {n : ℕ} {S : Finset (Var n)} {A : Formula n} (sub : ∀ q ∈ A, ∀ v ∈ q, v ∈ S) {Λ : Claim n → Prop}
    {c : Named S → F2} (solves : Solves (equationsOf S A) c) (secret : c (variablesOf S).secret = 1)
    (support : ∀ z, c z ≠ 0 → Λ ((variablesOf S).claim z)) : A.SatisfiedBy Λ := by
  refine satisfiedBy_iff.2 ⟨fun v => if h : v ∈ insert Var.secret S then c ⟨v, h⟩ else 0, (solves_equationsOf sub _).1 ?_,
    (dite_eq_left _).trans secret, fun t ρ => ?_⟩
  · simpa only [dite_eq_left (Subtype.property _)] using solves
  · dsimp only
    split_ifs with h
    exacts [support ⟨_, h⟩, fun ne => absurd rfl ne]

/-- **Derivations as programs** (Lemmas 8.9, 8.10 and 9.3). -/
theorem exists_programs {J : α → Type} [∀ a, Fintype (J a)] [∀ a, Coded (J a)] (hn : PTime e n) (hJ : Listed e J)
    {premise : ∀ p : Σ a, J a, Formula (n p.1)} {ρ : ∀ p : Σ a, J a, Claim (n p.1)} (hρ : PTime (ext e J) ρ)
    (derives : Derives (ext e J) premise fun p => .claim (ρ p)) (satisfiable : ∀ p, (premise p).SatisfiedBy fun _ => True) :
    ∃ (S : ∀ a, Finset (Var (n a))) (m : α → ℕ) (P : ∀ a, J a → Program (n a) (Register (n a) (Named (S a))) (m a)),
      PTime e S ∧ PTime e m ∧ PTime e P ∧ ∀ a j, (P a j).Valid ∧ (P a j).conclusion = ρ ⟨a, j⟩ ∧
        (∀ Λ, (premise ⟨a, j⟩).SatisfiedBy Λ → (P a j).premise.SatisfiedBy Λ) ∧ (P a j).Opens := by
  obtain ⟨length, line, hlength, hline, spec⟩ := derives
  obtain ⟨common, hcommon, long⟩ : ∃ common : α → ℕ, PTime e common ∧ ∀ a j, length ⟨a, j⟩ ≤ common a :=
    ⟨fun a => ∑ j, length ⟨a, j⟩, .sumNat (.univ hJ) hlength,
      fun a j => Finset.single_le_sum (f := fun j => length ⟨a, j⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)⟩
  obtain ⟨S, hS, sub⟩ : ∃ S : ∀ a, Finset (Var (n a)), PTime e S ∧ ∀ p i, ∀ q ∈ line p i, ∀ v ∈ q, v ∈ S p.1 := by
    have lines := (hlength.succ.range.flatMap (f := line) hline).flatten.toFinset
    refine ⟨_, PTime.biUnion (f := fun a j => ((List.range (length ⟨a, j⟩).succ).flatMap (line ⟨a, j⟩)).flatten.toFinset)
      (.univ hJ) lines, fun p i q hq v hv => ?_⟩
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_flatten, List.mem_flatMap, List.mem_range]
    refine ⟨p.2, Finset.mem_univ _, q, ?_, hv⟩
    obtain le | le := le_total i (length p)
    · exact ⟨i, Nat.lt_succ_of_le le, hq⟩
    · exact ⟨length p, Nat.lt_succ_self _, ((spec p).2.2 _ le_rfl).symm ▸ (spec p).2.2 i le ▸ hq⟩
  have hV : Listed e fun a => Named (S a) := by polytime
  have hvars : PTime e fun a => variablesOf (S a) := by polytime
  have hE : PTime (ext (ext e J) fun _ => ℕ) fun q => equationsOf (S q.1.1) (line q.1 q.2) := by polytime
  have hE' : PTime (ext (ext e J) fun _ => ℕ) fun q => equationsOf (S q.1.1) (line q.1 (q.2 + 1)) :=
    hE⟪fun q => ⟨q.1, q.2 + 1⟩⟫
  obtain ⟨M, hM, justifies⟩ := exists_ptime_justifies (n := fun q : Σ _ : Σ a, J a, ℕ => n q.1.1)
    (vars := fun q => variablesOf (S q.1.1)) hn.weaken.weaken (by polytime) hvars.weaken.weaken hE hE'
    fun q => exists_justifies ((spec q.1).2.1 q.2) (sub _ _) (sub _ _)
  have start (p Λ) (h : (premise p).SatisfiedBy Λ) := satisfiedBy_premise (A := line p) (sub p 0) ((spec p).1 ▸ h)
  refine ⟨S, _, fun a j => (variablesOf (S a)).compile (fun i => equationsOf (S a) (line ⟨a, j⟩ i)) (fun i => M ⟨⟨a, j⟩, i⟩)
    (common a) (named (S a) (.nil, some (ρ ⟨a, j⟩))), hS, by polytime, by polytime, fun a j => ?_⟩
  have result : (variablesOf (S a)).claim (named (S a) (.nil, some (ρ ⟨a, j⟩))) = ρ ⟨a, j⟩ := by
    have mem : ((.nil, some (ρ ⟨a, j⟩)) : Var (n a)) ∈ S a :=
      sub ⟨a, j⟩ (length ⟨a, j⟩) [.secret, (.nil, some (ρ ⟨a, j⟩))]
        (by simp [(spec ⟨a, j⟩).2.2 _ le_rfl, Formula.claim]) _ (by simp)
    simp [variablesOf, named, mem]
  refine ⟨?_, (Variables.conclusion_compile ..).trans result, fun Λ h => start _ Λ h .., ?_⟩
  · refine Variables.valid_compile _ _ _ _ _ (fun i => justifies ⟨⟨a, j⟩, i⟩) ?_
      ((start ⟨a, j⟩ _ (satisfiable _) ..).imp fun _ => And.left)
    simp [(spec ⟨a, j⟩).2.2 _ (long a j), equationsOf, Formula.claim, variablesOf, named]
  · refine Variables.opens_compile _ _ _ _ _ fun K c solves secret support => ?_
    have all (i) : (line ⟨a, j⟩ i).SatisfiedBy (·.TrueIn K) :=
      i.rec (satisfiedBy_of_solves (sub ⟨a, j⟩ 0) solves secret support) fun i => step_sound K ((spec _).2.1 i)
    obtain ⟨c, solves, secret, support⟩ := satisfiedBy_iff.1 ((spec ⟨a, j⟩).2.2 _ le_rfl ▸ all _)
    rw [result]
    exact support .nil _ fun zero => by simp [Formula.IsSharing, Formula.claim, secret, zero] at solves

end SymmetricActions.Cards
