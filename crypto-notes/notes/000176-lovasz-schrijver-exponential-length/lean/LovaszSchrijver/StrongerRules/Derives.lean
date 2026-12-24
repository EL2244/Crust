import LovaszSchrijver.Proofs.Lines
import Shared.ProofSystems.Derivation.Basic

/-!
# Building short derivations of bounded degree

The refutations of Proposition 8.1 are put together from pieces of the form "from the inequalities in `S`, those in `T`
follow in `n` more lines". An inequality `f ≥ 0` in the empty context is represented by the function `f`.
-/

noncomputable section

namespace LSLowerBound.StrongerRules
open ProofSystems BranchAndCut Line Finset
variable {W A : Type}

/-- Any derivation that contains the inequalities in `S` can be continued by at most `n` lines to one that contains those
in `T`. -/
def Derives (R : List (Line W) → Line W → Prop) (S T : Set ((W → Bool) → ℝ)) (n : ℕ) : Prop :=
  ∀ old, Derivation R old → (∀ f ∈ S, everywhere f ∈ old) →
    ∃ new, Derivation R new ∧ old ⊆ new ∧ (∀ f ∈ T, everywhere f ∈ new) ∧ new.length ≤ old.length + n

/-- An inference of LS_bc, or of one more rule, whose conclusion has degree at most `D` and fixes at most one
variable. -/
def Step [DecidableEq W] (rule : List (Line W) → Line W → Prop) (Φ : CNF W) (D : ℕ) (premises : List (Line W))
    (l : Line W) : Prop :=
  (Infers Φ premises l ∨ rule premises l) ∧ HasCubeDegreeLE l.f D ∧ {v | l.context v ≠ none}.Subsingleton

/-- A product of literals. -/
def product (literals : List (Literal W)) (x : W → Bool) : ℝ := (literals.map (literal · x)).prod

theorem degree_product (literals : List (Literal W)) : HasCubeDegreeLE (product literals) literals.length := by
  induction literals with
  | nil => exact .const 1
  | cons w _ ih => exact ((literal_affine w).mul ih).mono (by simp [add_comm])

namespace Derives
variable {R rule : List (Line W) → Line W → Prop} {S T U : Set ((W → Bool) → ℝ)} {f g h : (W → Bool) → ℝ} {m n D : ℕ}

theorem refl : Derives R S S 0 := fun old valid given => ⟨old, valid, .refl _, given, le_rfl⟩

theorem weaken (d : Derives R S T m) (sub : U ⊆ T) (le : m ≤ n) : Derives R S U n := fun old valid given =>
  (d old valid given).imp fun _ ⟨valid, grows, has, length⟩ => ⟨valid, grows, fun f hf => has f (sub hf), by omega⟩

theorem congr (d : Derives R S {f} m) (eq : ∀ x, g x = f x) (le : m ≤ n) : Derives R S {g} n :=
  d.weaken (by rw [funext eq]) le

theorem trans (first : Derives R S T m) (second : Derives R T U n) : Derives R S U (m + n) := by
  intro old valid given
  obtain ⟨mid, valid, grows, has, length⟩ := first old valid given
  obtain ⟨new, valid, grows', has', length'⟩ := second mid valid has
  exact ⟨new, valid, List.Subset.trans grows grows', has', by omega⟩

theorem union (first : Derives R S T m) (second : Derives R S U n) : Derives R S (T ∪ U) (m + n) := by
  intro old valid given
  obtain ⟨mid, valid, grows, has, length⟩ := first old valid given
  obtain ⟨new, valid, grows', has', length'⟩ := second mid valid fun f hf => grows (given f hf)
  exact ⟨new, valid, List.Subset.trans grows grows', fun f hf => hf.elim (fun hf => grows' (has f hf)) (has' f),
    by omega⟩

theorem image (s : Finset A) {f : A → (W → Bool) → ℝ} (each : ∀ a ∈ s, Derives R S {f a} n) :
    Derives R S (f '' s) (#s * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact refl.weaken (by simp) (Nat.zero_le _)
  | insert a s ha ih =>
    exact ((each a (mem_insert_self a s)).union (ih fun b hb => each b (mem_insert_of_mem hb))).weaken
      (by simp [Set.image_insert_eq]) (by simp [ha, add_mul, add_comm])

variable [DecidableEq W] {Φ : CNF W}

/-- One inference. -/
theorem step (premises : List ((W → Bool) → ℝ)) (known : ∀ p ∈ premises, p ∈ S)
    (infers : Infers Φ (premises.map everywhere) (everywhere f) ∨ rule (premises.map everywhere) (everywhere f))
    (degree : HasCubeDegreeLE f D) : Derives (Step rule Φ D) S {f} 1 := fun old valid given =>
  ⟨_ :: old, valid.cons ⟨infers, degree, by simp [everywhere]⟩ (List.forall_mem_map.2 fun p hp => given p (known p hp)),
    by simp, by simp, le_rfl⟩

/-- A nonnegative constant is a square. -/
theorem const {c : ℝ} (hc : 0 ≤ c) : Derives (Step rule Φ D) S {fun _ => c} 1 :=
  step [] nofun (.inl (.product [] [] (fun _ => √c) (by simp) nofun (.const _) fun x _ => by
    simp [everywhere, Real.sq_sqrt hc])) (.const c)

/-- A nonnegative combination of two lines. -/
theorem combine (df : Derives (Step rule Φ D) S {f} m) (dg : Derives (Step rule Φ D) S {g} n) (a b : ℝ)
    (eq : ∀ x, h x = a * f x + b * g x) (signs : 0 ≤ a ∧ 0 ≤ b := by norm_num) :
    Derives (Step rule Φ D) S {h} (m + n + 1) := by
  refine (df.union dg).trans fun old valid given => ?_
  have degree (p) (hp : p ∈ ({f} ∪ {g} : Set _)) : HasCubeDegreeLE p D :=
    valid.forall_mem (P := fun l => HasCubeDegreeLE l.f D) (fun _ _ step _ => step.2.1) _ (given p hp)
  exact step (S := {f} ∪ {g}) [f, g] (by simp)
    (.inl (.sum [(a, everywhere f), (b, everywhere g)] (by simp [signs, everywhere_serves])
      fun x _ => by simp [everywhere, eq]))
    ((((degree f (by simp)).const_mul a).add ((degree g (by simp)).const_mul b)).congr fun x => (eq x).symm)
    old valid given

theorem sum (terms : List A) {f : A → (W → Bool) → ℝ} (each : ∀ a ∈ terms, Derives (Step rule Φ D) S {f a} n) :
    Derives (Step rule Φ D) S {fun x => (terms.map (f · x)).sum} (terms.length * (n + 1) + 1) := by
  induction terms with
  | nil => exact (const le_rfl).congr (by simp) (by simp)
  | cons a terms ih =>
    rw [List.forall_mem_cons] at each
    exact (each.1.combine (ih each.2) 1 1 fun _ => rfl).congr (by simp) (by rw [List.length_cons]; linarith)

theorem literals (literals : List (Literal W)) (short : literals.length ≤ D) :
    Derives (Step rule Φ D) S {product literals} 1 :=
  step [] nofun (.inl (.product literals [] (fun _ => 1) (by simp) nofun (.const 1) fun x _ => by
    simp [everywhere, product])) ((degree_product literals).mono short)

/-- The axiom of a clause, multiplied by literals. -/
theorem literals_mul_clause (literals : List (Literal W)) (short : literals.length < D) {C : Clause W} (hC : C ∈ Φ) :
    Derives (Step rule Φ D) S {fun x => product literals x * (∑ w ∈ C.toFinset, literal w x - 1)} 2 := by
  have clause : Derives (Step rule Φ D) S {fun x => ∑ w ∈ C.toFinset, literal w x - 1} 1 :=
    step [] nofun (.inl (.clause hC fun _ _ => rfl)) ((clause_affine C).mono (by omega))
  refine clause.trans (step [_] (List.forall_mem_singleton.2 (Set.mem_singleton _))
    (.inl (.product literals _ (fun _ => 1) (by simp) ?_ (.const 1) fun x _ => by simp [everywhere, product]))
    (((degree_product literals).mul (clause_affine C)).mono short))
  exact List.forall_mem_singleton.2 ⟨everywhere_linear (clause_affine C), everywhere_serves _ _⟩

theorem refutation (d : Derives (Step rule Φ D) ∅ {fun _ => -1} n) :
    ∃ lines, RefutationWith rule Φ lines ∧ lines.length ≤ n ∧
      ∀ l ∈ lines, HasCubeDegreeLE l.f D ∧ {v | l.context v ≠ none}.Subsingleton := by
  obtain ⟨lines, valid, -, has, length⟩ := d [] .nil nofun
  exact ⟨lines, ⟨valid.mono fun _ _ => And.left, has _ rfl⟩, by simpa using length,
    valid.forall_mem fun _ _ step _ => step.2⟩

end Derives
end LSLowerBound.StrongerRules
