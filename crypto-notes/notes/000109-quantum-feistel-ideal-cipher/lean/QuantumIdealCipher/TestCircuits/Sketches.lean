import QuantumIdealCipher.Background.Forms
import Shared.LinearAlgebra.Subspaces

/-! # Symbolic states up to a change of variables

All that matters about the words of a symbolic state is which of their sums lie in `K`, and what those sums are. We call
this the *knowledge* of the state. It decides every test, and two states have the same knowledge exactly when they
differ by a change of variables that fixes `K`. So a circuit can be run on knowledge, which takes the place of the
paper's Lemma 8.3(b).

A *sketch* describes a state in which some registers hold fresh uniform words that have not been given a name. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix
variable {C W V : Type} [Fintype W] [AddCommGroup V] [Module F2 V] {K : Submodule F2 V}

/-- A control value, and for each register a formal sum, or `none` for a fresh uniform word. -/
abbrev Sketch (C W V : Type) : Type := C × (W → Option V)

/-- The registers that `a` chooses all have names, and their sum is `v`. -/
def Sums (x : W → Option V) (a : Form W) (v : V) : Prop :=
  (∀ i, x i = none → a i = 0) ∧ combine (fun i => (x i).getD 0) a = v

namespace Sums
variable {x : W → Option V} {a b : Form W} {u v : V}

theorem zero : Sums x 0 0 := ⟨fun _ _ => rfl, map_zero _⟩

theorem add (ha : Sums x a u) (hb : Sums x b v) : Sums x (a + b) (u + v) :=
  ⟨fun i hi => by rw [Pi.add_apply, ha.1 i hi, hb.1 i hi, add_zero], by rw [map_add, ha.2, hb.2]⟩

theorem smul (c : F2) (ha : Sums x a u) : Sums x (c • a) (c • u) :=
  ⟨fun i hi => by rw [Pi.smul_apply, ha.1 i hi, smul_zero], by rw [map_smul, ha.2]⟩

theorem sum {ι : Type} (t : Finset ι) {a : ι → Form W} {v : ι → V} (h : ∀ j ∈ t, Sums x (a j) (v j)) :
    Sums x (∑ j ∈ t, a j) (∑ j ∈ t, v j) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => (h j hj).1 i hi
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj).2

theorem reg [DecidableEq W] {i : W} (h : x i = some v) : Sums x (.reg i) v :=
  ⟨fun j hj => Pi.single_eq_of_ne (fun e => by simp [e, h] at hj) _, by simp [h]⟩

/-- If each named word of `y` is a sum of words of `x`, then so is each sum of them. -/
theorem subst {W' : Type} [Fintype W'] {y : W' → Option V} {M : Matrix W' W F2} {a : Form W'} (h : Sums y a v)
    (hM : ∀ i w, y i = some w → Sums x (M i) w) : Sums x (a ᵥ* M) v := by
  rw [← h.2, vecMul_eq_sum, combine_eq_sum]
  refine sum _ fun i _ => ?_
  cases hi : y i with
  | none => simpa [h.1 i hi] using zero
  | some w => simpa [hi] using (hM i w hi).smul (a i)

end Sums

@[simp] theorem sums_some {x : W → V} {a : Form W} {v : V} : Sums (fun i => some (x i)) a v ↔ combine x a = v := by
  simp [Sums]

/-! ## Knowledge decides the tests -/

/-- Which sums of words are known outside, with their values. -/
abbrev Knowledge (W V : Type) : Type := Form W → V → Prop

/-- The knowledge of the words `x`, if the subspace `K` is known outside. -/
def knowledge (K : Submodule F2 V) (x : W → Option V) : Knowledge W V := fun a v => Sums x a v ∧ v ∈ K

/-- A sum is zero if it is known to be. A direction is uniform if moving in it changes no known sum. -/
def Knowledge.Passes (R : Knowledge W V) : TestKind → Form W → Prop
  | .equality, a => R a 0
  | .uniformity, u => ∀ a v, R a v → a ⬝ᵥ u = 0

theorem Knowledge.equality_iff {x : W → Option V} {a : Form W} : (knowledge K x).Passes .equality a ↔ Sums x a 0 :=
  and_iff_left K.zero_mem

theorem Sums.functional {x : W → Option V} {a u : Form W} {v : V} (h : Sums x a v) {f : V →ₗ[F2] F2}
    (hf : ∀ i w, x i = some w → f w = u i) : f v = a ⬝ᵥ u := by
  rw [← h.2, map_combine]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : x i with
  | none => simp [h.1 i hi]
  | some w => simp [hi, hf i w hi]

/-- The values that a functional is forced to have, if it vanishes on `K` and takes each named word `x i` to `u i`. -/
def forcedValues (K : Submodule F2 V) (x : W → Option V) (u : Form W) : Submodule F2 (V × F2) where
  carrier := {p | ∃ a v, Sums x a v ∧ v + p.1 ∈ K ∧ a ⬝ᵥ u = p.2}
  zero_mem' := ⟨0, 0, .zero, by simp, by simp⟩
  add_mem' := by
    rintro p p' ⟨a, v, sums, known, value⟩ ⟨a', v', sums', known', value'⟩
    refine ⟨a + a', v + v', sums.add sums', ?_, (add_dotProduct ..).trans (congrArg₂ _ value value')⟩
    rw [Prod.fst_add, add_add_add_comm]
    exact K.add_mem known known'
  smul_mem' := by
    rintro c p ⟨a, v, sums, known, value⟩
    refine ⟨c • a, c • v, sums.smul c, ?_, (smul_dotProduct ..).trans (congrArg _ value)⟩
    rw [Prod.smul_fst, ← smul_add]
    exact K.smul_mem c known

/-- A uniformity test on a sketch only looks at the named words. -/
theorem Knowledge.uniformity_iff {x : W → Option V} {u : Form W} :
    (knowledge K x).Passes .uniformity u ↔
      ∃ f : V →ₗ[F2] F2, (∀ v ∈ K, f v = 0) ∧ ∀ i w, x i = some w → f w = u i := by
  classical
  refine ⟨fun passes => ?_, fun ⟨f, hK, hf⟩ a v h => by rw [← h.1.functional hf, hK v h.2]⟩
  -- The test says that the value 1 is not forced at zero. So the forced values extend to a functional.
  have consistent : (0, 1) ∉ forcedValues K x u := fun ⟨a, v, sums, known, value⟩ =>
    zero_ne_one ((passes a v ⟨sums, by simpa using known⟩).symm.trans value)
  obtain ⟨g, one, kills⟩ := Submodule.exists_dual_eq_one_of_notMem consistent
  have forced {v c} (h : (v, c) ∈ forcedValues K x u) : g (v, 0) = c := by
    have split : (v, c) = (v, 0) + c • ((0, 1) : V × F2) := by simp
    have zero := kills _ h
    rw [split, map_add, map_smul, one, xor_eq_zero] at zero
    simpa using zero
  refine ⟨g ∘ₗ LinearMap.inl F2 V F2, fun v hv => forced ⟨0, 0, .zero, by simpa, by simp⟩, fun i w hi => ?_⟩
  exact forced ⟨.reg i, w, .reg hi, by simp [ZModModule.add_self], by simp [Form.reg]⟩

/-- If every word has a name, the tests are those of symbolic execution. -/
theorem passes_knowledge (K : Submodule F2 V) (kind : TestKind) (x : W → V) :
    (knowledge K fun i => some (x i)).Passes kind = Passes K kind x := by
  ext a
  cases kind
  · exact Knowledge.equality_iff.trans sums_some
  · simp [Knowledge.uniformity_iff, Passes]

variable [DecidableEq W]

/-- **Naming fresh words.** They may be given any names under which they are uniform. -/
theorem knowledge_eq_of_names {x y : W → Option V}
    (h : ∀ i, x i = y i ∨ x i = none ∧ (knowledge K y).Passes .uniformity (.reg i)) :
    knowledge K x = knowledge K y := by
  have same {a : Form W} (named : ∀ i, x i = none → a i = 0) :
      combine (fun i => (x i).getD 0) a = combine (fun i => (y i).getD 0) a := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with equal | ⟨fresh, -⟩
    · simp [equal]
    · simp [named i fresh]
  ext a v
  constructor
  · rintro ⟨⟨named, value⟩, known⟩
    exact ⟨⟨fun i hi => named i ((h i).elim (·.trans hi) (·.1)), (same named).symm.trans value⟩, known⟩
  · -- A uniform word occurs in no known sum.
    rintro ⟨sums, known⟩
    have named (i) (hi : x i = none) : a i = 0 := by
      rcases h i with equal | ⟨-, uniform⟩
      · exact sums.1 i (equal ▸ hi)
      · simpa [Form.reg] using uniform a v ⟨sums, known⟩
    exact ⟨⟨named, (same named).trans sums.2⟩, known⟩

/-! ## Running a circuit on knowledge -/

/-- The effect of a step on the control value and the knowledge. -/
def Step.runKnowledge : Step C W → C × Knowledge W V → C × Knowledge W V
  | .linear π M, (c, R) => (π c, fun a => R (a ᵥ* (M c).val))
  | .test kind tree _, (c, R) => ((tree c).leafAt (R.Passes kind) c, R)

/-- The control value and the knowledge of the states that a sketch describes. -/
def Sketch.known (K : Submodule F2 V) (s : Sketch C W V) : C × Knowledge W V := (s.1, knowledge K s.2)

/-- The sketch in which every word has a name. -/
def Sketch.named (s : C × (W → V)) : Sketch C W V := (s.1, fun i => some (s.2 i))

/-- The circuit takes the states that `s` describes to states that `t` describes. -/
def TestCircuit.Moves (T : TestCircuit C W) (K : Submodule F2 V) (s t : Sketch C W V) : Prop :=
  T.foldl (fun state S => S.runKnowledge state) (s.known K) = t.known K

/-- The sums that are known. -/
def Knowledge.sums (R : Knowledge W V) : Set (Form W) := {a | ∃ v, R a v}

omit [Module F2 V] in
/-- A step neither creates nor destroys uniform words: the number of known sums stays the same. -/
theorem Step.ncard_sums_runKnowledge (S : Step C W) (z : C × Knowledge W V) :
    (S.runKnowledge z).2.sums.ncard = z.2.sums.ncard := by
  obtain ⟨c, R⟩ := z
  rcases S with ⟨π, M⟩ | _
  · exact Set.ncard_preimage_of_injective_subset_range (s := R.sums) (vecMul_injective_of_isUnit (M c).isUnit)
      fun a _ => vecMul_surjective_iff_isUnit.2 (M c).isUnit a
  · rfl

namespace TestCircuit.Moves
variable {T T' : TestCircuit C W} {s s' t t' : Sketch C W V} {c : C} {x y : W → Option V}

theorem refl (s : Sketch C W V) : Moves [] K s s := rfl

theorem append (h : T.Moves K s t) (h' : T'.Moves K t t') : (T ++ T').Moves K s t' := by
  rw [Moves, List.foldl_append, h, h']

theorem congr (h : T.Moves K s t) (hs : s'.known K = s.known K) (ht : t'.known K = t.known K) : T.Moves K s' t' := by
  rwa [Moves, hs, ht]

theorem unique (h : T.Moves K s t) (h' : T.Moves K s t') : t.known K = t'.known K := Eq.trans (Eq.symm h) h'

/-- A linear step, if its matrix and the inverse express the named words of each sketch in those of the other. -/
theorem linear (π : Equiv.Perm C) {M : C → (Matrix W W F2)ˣ} (forward : ∀ i v, y i = some v → Sums x ((M c).val i) v)
    (backward : ∀ i v, x i = some v → Sums y ((M c)⁻¹.val i) v) : Moves [.linear π M] K (c, x) (π c, y) := by
  have sums (a v) : Sums x (a ᵥ* (M c).val) v ↔ Sums y a v := by
    refine ⟨fun h => ?_, fun h => h.subst forward⟩
    have back := h.subst backward
    rwa [vecMul_vecMul, Units.mul_inv, vecMul_one] at back
  exact Prod.ext rfl (funext₂ fun a v => propext (and_congr_left' (sums a v)))

theorem test (kind : TestKind) (tree : C → DecisionTree (Form W) (Equiv.Perm C)) (stays) (c : C) (x : W → Option V) :
    Moves [.test kind tree stays] K (c, x) ((tree c).leafAt ((knowledge K x).Passes kind) c, x) := rfl

/-- On sketches in which every word has a name, this is symbolic execution. -/
theorem run (T : TestCircuit C W) (K : Submodule F2 V) (s : C × (W → V)) :
    T.Moves K (.named s) (.named (T.run K s)) := by
  induction T generalizing s with
  | nil => rfl
  | cons S T ih =>
    refine append (T := [S]) ?_ (ih (S.run (Passes K) s))
    obtain ⟨c, x⟩ := s
    cases S with
    | linear π M =>
      have substituted (a) : combine x (a ᵥ* (M c).val) = combine (fun i => combine x ((M c).val i)) a :=
        sums_some.1 ((sums_some.2 rfl).subst fun _ _ same => sums_some.2 (Option.some.inj same))
      refine Prod.ext rfl (funext₂ fun a v => propext (and_congr_left' ?_))
      exact sums_some.trans ((substituted a).congr_left.trans sums_some.symm)
    | test kind tree stays =>
      have tested := test (K := K) kind tree stays c fun i => some (x i)
      rwa [passes_knowledge] at tested

/-- What a run on sketches says about a symbolic execution. -/
theorem known_run (h : T.Moves K s t) {z : C × (W → V)} (hz : (Sketch.named z).known K = s.known K) :
    (Sketch.named (T.run K z)).known K = t.known K :=
  (run T K z).unique (h.congr hz rfl)

theorem ncard_sums (h : T.Moves K s t) : (knowledge K t.2).sums.ncard = (knowledge K s.2).sums.ncard := by
  change (t.known K).2.sums.ncard = _
  rw [← h]
  exact List.foldlRecOn (motive := fun z : C × Knowledge W V => z.2.sums.ncard = _) T _ rfl
    fun z same S _ => (S.ncard_sums_runKnowledge z).trans same

/-- So a circuit cannot have the sole effect of turning fresh words into zeros. -/
theorem eq_of_spent (h : T.Moves K s t ∨ T.Moves K t s) (spent : ∀ i, s.2 i = t.2 i ∨ s.2 i = none ∧ t.2 i = some 0) :
    s.2 = t.2 := by
  have values : (fun i => (s.2 i).getD 0) = fun i => (t.2 i).getD 0 :=
    funext fun i => by rcases spent i with _ | ⟨_, _⟩ <;> simp [*]
  have more : (knowledge K s.2).sums ⊆ (knowledge K t.2).sums := fun a ⟨v, ⟨named, value⟩, known⟩ =>
    ⟨v, ⟨fun i hi => named i ((spent i).elim (·.trans hi) (·.1)), values ▸ value⟩, known⟩
  have same := Set.eq_of_subset_of_ncard_le more (h.elim (·.ncard_sums.le) (·.ncard_sums.ge))
  refine funext fun i => (spent i).elim id fun ⟨fresh, zero⟩ => ?_
  -- A zero is a known sum, and a fresh word is not.
  obtain ⟨v, sums, -⟩ : Form.reg i ∈ (knowledge K s.2).sums := same ▸ ⟨0, .reg zero, K.zero_mem⟩
  simpa [Form.reg_apply] using sums.1 i fresh

end TestCircuit.Moves
end QuantumIdealCipher
