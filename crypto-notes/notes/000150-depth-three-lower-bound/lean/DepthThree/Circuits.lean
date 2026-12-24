import DepthThree.Definitions
import Shared.Complexity.Boolean.GateSets

/-!
# Guessing and checking, and the size of subfunctions
-/

noncomputable section

namespace DepthThree

open Complexity Finset

variable {ι κ G T : Type} {D L s d : ℕ} {f : (ι → 𝔽₂) → 𝔽₂}

/-- The test `check` reads at most `L` variables. -/
def ReadsAtMost (L : ℕ) (check : (ι → Bool) → Prop) : Prop :=
  ∃ I : Finset ι, #I ≤ L ∧ DependsOn check I

/-- The test `check` is the AND of some wires of a circuit with `s` gates and depth `d`. -/
def IsAndOf (s d : ℕ) (check : (ι → Bool) → Prop) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (u : (ι → Bool) → T → Bool),
    MapInSizeDepth .andOr u s d ∧ ∀ x, check x ↔ ∀ t, u x t = true

theorem IsAndOf.mono {s' d' : ℕ} {check : (ι → Bool) → Prop} (h : IsAndOf s d check) (hs : s ≤ s') (hd : d ≤ d') :
    IsAndOf s' d' check :=
  let ⟨T, _, u, circuit, iff⟩ := h
  ⟨T, inferInstance, u, circuit.mono hs hd, iff⟩

/-- An AND of ANDs is one AND. -/
theorem IsAndOf.all [Fintype T] {check : T → (ι → Bool) → Prop} (h : ∀ t, IsAndOf s d (check t)) :
    IsAndOf (Fintype.card T * s) d fun x => ∀ t, check t x := by
  choose U _ u circuit iff using h
  exact ⟨Σ t, U t, inferInstance, fun x p => u p.1 x p.2, by simpa using MapInSizeDepth.sigma circuit,
    fun x => by simp only [iff, Sigma.forall]⟩

open Classical in
/-- One more gate computes the test or its negation. -/
theorem IsAndOf.gate {check : (ι → Bool) → Prop} (h : IsAndOf s d check) (b : Bool) :
    InSizeDepth .andOr (fun x => b ^^ decide (check x)) (s + 1) (d + 1) := by
  obtain ⟨T, _, u, circuit, iff⟩ := h
  exact ((inSizeDepth_forall (fun _ : T => true) b).comp circuit).congr fun x =>
    congrArg (b ^^ ·) (decide_eq_decide.2 (iff x))

/-- A test that reads few variables is a CNF, with one clause for each wrong setting. -/
theorem ReadsAtMost.isAndOf {check : (ι → Bool) → Prop} (h : ReadsAtMost L check) : IsAndOf (2 ^ L) 1 check := by
  classical
  obtain ⟨I, small, reads⟩ := h
  let Wrong := {z : I → Bool // ∃ x, (∀ i : I, x i = z i) ∧ ¬check x}
  have clause (w : Wrong) := (inSizeDepth_forall w.1 true).rename (Subtype.val : I → ι)
  have few : Fintype.card Wrong * 1 ≤ 2 ^ L :=
    (mul_one _).trans_le ((Fintype.card_subtype_le _).trans (by simpa using Nat.pow_le_pow_right two_pos small))
  refine ⟨Wrong, inferInstance, _, (MapInSizeDepth.pi clause).mono few le_rfl, fun x => ?_⟩
  simp only [Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨fun pass ⟨z, y, hy, fails⟩ hx => fails ?_, fun pass => by_contra fun fails => ?_⟩
  · exact (reads fun i hi => (hx ⟨i, hi⟩).trans (hy ⟨i, hi⟩).symm).mp pass
  · exact pass ⟨fun i => x i, x, fun _ => rfl, fails⟩ fun _ => rfl

/-- **The classical circuit for parity.** Cut the `L^(d+1)` variables into `L` parts, and exclude every wrong guess of
their parities. -/
theorem isAndOf_parity (L d : ℕ) : ∀ {J : Type} [Fintype J] (v : J → ι) (c : 𝔽₂), Fintype.card J ≤ L ^ (d + 1) →
    IsAndOf (2 ^ (L * (2 * d + 1))) (d + 1) fun x => ∑ j, cubePoint x (v j) = c := by
  classical
  induction d with
  | zero =>
    refine fun v c small => (ReadsAtMost.isAndOf (L := L) ⟨univ.image v, card_image_le.trans (by simpa using small),
      fun x y same => congrArg (· = c) (sum_congr rfl fun j _ => ?_)⟩).mono (by simp) le_rfl
    simp only [cubePoint, same _ (mem_image_of_mem _ (mem_univ j))]
  | succ d ih =>
    intro J _ v c small
    obtain ⟨cell⟩ : Nonempty (J ↪ Fin L × Fin (L ^ (d + 1))) :=
      Function.Embedding.nonempty_of_card_le (by simpa [← pow_succ'] using small)
    have part (t : Fin L) (c : 𝔽₂) := ih (fun j : {j // (cell j).1 = t} => v j) c <|
      (Fintype.card_le_of_injective (fun j => (cell j.1).2) fun j j' eq =>
        Subtype.ext (cell.injective (Prod.ext (j.2.trans j'.2.symm) eq))).trans_eq (Fintype.card_fin _)
    have wrong (η : {η : Fin L → 𝔽₂ // ∑ t, η t ≠ c}) := (IsAndOf.all fun t => part t (η.1 t)).gate true
    refine ⟨_, inferInstance, _, (MapInSizeDepth.pi wrong).mono ?_ le_rfl, fun x => ?_⟩
    · have guesses : Fintype.card {η : Fin L → 𝔽₂ // ∑ t, η t ≠ c} ≤ 2 ^ L :=
        (Fintype.card_subtype_le _).trans (by simp)
      have one : 1 ≤ 2 ^ (L * (2 * d + 1)) := Nat.one_le_two_pow
      have : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
      rw [Fintype.card_fin, show L * (2 * (d + 1) + 1) = L + (L + L * (2 * d + 1)) by ring, pow_add, pow_add]
      exact Nat.mul_le_mul guesses (le_trans (by linarith) (Nat.mul_le_mul_right _ this))
    · simp only [Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [← Fintype.sum_fiberwise fun j => (cell j).1]
      exact ⟨fun eq η pass => η.2 ((sum_congr rfl fun t _ => (pass t).symm).trans eq),
        fun pass => by_contra fun ne => pass ⟨_, ne⟩ fun _ => rfl⟩

/-- **Guess and check.** The circuit has one AND for each guess, and an OR of these. -/
theorem hasCircuit_of_guesses [Fintype G] [Fintype T] {check : G → T → (ι → Bool) → Prop}
    (h : ∀ g t, IsAndOf s d (check g t)) (correct : ∀ x, f (cubePoint x) = 1 ↔ ∃ g, ∀ t, check g t x) :
    HasCircuit (d + 2) f (Fintype.card G * (Fintype.card T * s + 1) + 1) :=
  (InSizeDepth.any fun g => (IsAndOf.all (h g)).gate false).congr fun x => decide_eq_decide.2 (by simp [correct])

/-- From depth two on, `size D f` is the least size of a circuit for `f`. -/
theorem size_le_iff [Fintype ι] (two : 2 ≤ D) : size D f ≤ s ↔ HasCircuit D f s := by
  have table := (ReadsAtMost.isAndOf (check := fun x => f (cubePoint x) = 1)
    ⟨univ, le_rfl, (dependsOn_univ _).mono coe_univ.ge⟩).gate false
  have attained : HasCircuit D f (size D f) :=
    Nat.sInf_mem (s := {s | HasCircuit D f s}) ⟨_, (table.mono le_rfl two).congr (by simp)⟩
  exact ⟨fun le => InSizeDepth.mono attained le le_rfl, fun h => Nat.sInf_le h⟩

/-- Replacing variables by variables and constants does not increase the size. -/
theorem size_subst_le [Fintype ι] (two : 2 ≤ D) (f : (ι → 𝔽₂) → 𝔽₂) (w : ι → κ ⊕ 𝔽₂) :
    (size D fun x => f fun i => (w i).elim x id) ≤ size D f := by
  have bits (x : κ → Bool) : ∀ v : κ ⊕ 𝔽₂,
      v.elim (cubePoint x) id = if (v.map id (decide <| · = 1)).elim x id then 1 else 0
    | .inl _ => rfl
    | .inr c => (by decide : ∀ c : 𝔽₂, c = if decide (c = 1) = true then 1 else 0) c
  have circuit := InSizeDepth.subst ((size_le_iff (f := f) two).1 le_rfl) fun i => (w i).map id (decide <| · = 1)
  exact Nat.sInf_le (circuit.congr fun x => congrArg (fun y => decide (f y = 1)) (funext fun i => bits x (w i)))

/-- Variables that a function ignores do not change its size. -/
theorem size_rename [Fintype ι] [Fintype κ] (two : 2 ≤ D) (f : (ι → 𝔽₂) → 𝔽₂) {e : ι → κ} (inj : Function.Injective e) :
    (size D fun z : κ → 𝔽₂ => f fun i => z (e i)) = size D f := by
  refine le_antisymm (size_subst_le two f fun i => .inl (e i)) ?_
  simpa only [inj.extend_apply, Sum.elim_inl] using
    size_subst_le two (fun z : κ → 𝔽₂ => f fun i => z (e i)) (Function.extend e .inl fun _ => .inr 0)

/-- A circuit has to work for every choice of the coefficients. -/
theorem size_fix_le [Fintype ι] [Fintype κ] (two : 2 ≤ D) (f : (κ ⊕ ι → 𝔽₂) → 𝔽₂) (a : κ → 𝔽₂) :
    (size D fun x => f (Sum.elim a x)) ≤ size D f :=
  le_of_eq_of_le (congrArg _ (funext fun x => congrArg f (funext fun i => by cases i <;> rfl)))
    (size_subst_le two f (Sum.elim (fun e => .inr (a e)) .inl))

end DepthThree
