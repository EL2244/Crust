import FregeModP.UpperBounds.Rules
/-!
# A winning strategy is a short refutation

For each position of the game, from the end backwards, derive that the answers given so far are not all true. A
strategy with h rounds has 2^O(h) positions, and each line is about a conjunction of h questions.
-/
namespace FregeModP.UpperBounds
open ProofSystems
open Scheme (x y z)
variable {p : ℕ} {V : Type}

namespace Game
variable {G : Game p V} {n h R : ℕ} {A B C : Formula p V} {Γ : List (Literal (Formula p V))}

theorem Derives.infer₀ (θ : Scheme) (hA : G.Allows A) (hB : G.Allows B) (mem : ([], θ) ∈ rules := by decide) :
    G.Derives (n + 1) (θ.inst A B B) :=
  .rule [] θ mem hA hB hB (by simp)

theorem Derives.infer₁ (η θ : Scheme) (hA : G.Allows A) (hB : G.Allows B) (hC : G.Allows C)
    (premise : G.Derives n (η.inst A B C)) (mem : ([η], θ) ∈ rules := by decide) : G.Derives (n + 1) (θ.inst A B C) :=
  .rule [η] θ mem hA hB hC (by simp [premise])

theorem Derives.infer₂ (η η' θ : Scheme) (hA : G.Allows A) (hB : G.Allows B) (hC : G.Allows C)
    (first : G.Derives n (η.inst A B C)) (second : G.Derives n (η'.inst A B C))
    (mem : ([η, η'], θ) ∈ rules := by decide) : G.Derives (n + 1) (θ.inst A B C) :=
  .rule [η, η'] θ mem hA hB hC (by simp [first, second])

/-- Limits that leave room for the conjunction of `R` answers, and for an evident clause. -/
abbrev widen (G : Game p V) (R : ℕ) : Game p V := ⟨G.Given, G.gates, G.logSize + R + 5, G.depth + 1⟩

theorem allows_widen {σ d : ℕ} (h : Within G.gates σ d A) (hσ : σ ≤ G.logSize + R + 5 := by omega)
    (hd : d ≤ G.depth + 1 := by omega) : (G.widen R).Allows A :=
  h.mono hσ hd

/-- At most `R` answers to allowed questions. -/
structure Position (G : Game p V) (R : ℕ) (Γ : List (Literal (Formula p V))) : Prop where
  allowed : ∀ a ∈ Γ, G.Allows a.1
  short : Γ.length ≤ R

theorem Position.allows (hΓ : G.Position R Γ) : (G.widen R).Allows (conjunction Γ) :=
  allows_widen (.conjunction hΓ.allowed hΓ.short)

theorem Position.derives_mem (hΓ : G.Position R Γ) {a} (ha : a ∈ Γ) :
    (G.widen R).Derives Γ.length (.or (conjunction Γ).not (signed a)) := by
  induction Γ with
  | nil => cases ha
  | cons b Γ ih =>
    have rest : G.Position R Γ := ⟨(List.forall_mem_cons.1 hΓ.allowed).2, Nat.le_of_succ_le hΓ.short⟩
    have first : (G.widen R).Allows (signed b) := allows_widen (hΓ.allowed b (by simp)).signed
    rcases List.mem_cons.1 ha with rfl | later
    · exact .infer₀ (∼(x ⋏ y) ⋎ x) first rest.allows
    · exact .infer₁ (∼y ⋎ z) (∼(x ⋏ y) ⋎ z) first rest.allows (allows_widen (hΓ.allowed a ha).signed) (ih rest later)

/-- The end of the game: some question has been answered in both ways. -/
theorem Position.derives_not (hΓ : G.Position R Γ) (impossible : ∀ α : Answers p V, ¬∀ a ∈ Γ, α a.1 = a.2) :
    (G.widen R).Derives (Γ.length + 1) (conjunction Γ).not := by
  classical
  obtain ⟨A, yes, no⟩ : ∃ A, (A, true) ∈ Γ ∧ (A, false) ∈ Γ := by
    by_contra consistent
    refine impossible (fun A => (A, true) ∈ Γ) ?_
    rintro ⟨A, _ | _⟩ <;> grind
  have allowed : (G.widen R).Allows A := allows_widen (hΓ.allowed _ yes)
  exact .infer₂ (∼y ⋎ x) (∼y ⋎ ∼x) (∼y) allowed hΓ.allows allowed (hΓ.derives_mem yes) (hΓ.derives_mem no)

theorem Evident.position {C : Clause (Formula p V)} (evident : G.Evident C) : G.Position 3 C := by
  refine ⟨?_, by cases evident <;> simp⟩
  cases evident with
  | question allowed | given allowed => simpa using allowed
  | const b => simpa using Within.const b
  | not a allowed => simpa using ⟨allowed.of_not, allowed⟩
  | or a b allowed =>
    simp only [List.forall_mem_cons]
    exact ⟨allowed.of_or.1, allowed.of_or.2, allowed, nofun⟩
  | and a b allowed =>
    simp only [List.forall_mem_cons]
    exact ⟨allowed.of_and.1, allowed.of_and.2, allowed, nofun⟩

theorem Evident.derives {C : Clause (Formula p V)} (evident : G.Evident C) :
    (G.widen R).Derives (n + 1) (bigOr (C.map signed)) := by
  have row (θ : Scheme) {A B} (allowed : G.Allows A ∧ G.Allows B) (mem : ([], θ) ∈ rules := by decide) :
      (G.widen R).Derives (n + 1) (θ.inst A B B) := .infer₀ θ (allows_widen allowed.1) (allows_widen allowed.2) mem
  cases evident with
  | question allowed => exact row (x ⋎ ∼x) ⟨allowed, allowed⟩
  | given allowed given => exact .given (allows_widen allowed) given
  | const b =>
    cases b
    exacts [row ∼(.const false) ⟨.const true, .const true⟩, row (.const true) ⟨.const true, .const true⟩]
  | not a allowed =>
    cases a
    exacts [row (∼x ⋎ ∼∼x) ⟨allowed.of_not, allowed⟩, row (x ⋎ ∼x) ⟨allowed.of_not, allowed⟩]
  | or a b allowed =>
    cases a <;> cases b
    exacts [row (x ⋎ y ⋎ ∼(x ⋎ y)) allowed.of_or, row (x ⋎ ∼y ⋎ (x ⋎ y)) allowed.of_or,
      row (∼x ⋎ y ⋎ (x ⋎ y)) allowed.of_or, row (∼x ⋎ ∼y ⋎ (x ⋎ y)) allowed.of_or]
  | and a b allowed =>
    cases a <;> cases b
    exacts [row (x ⋎ y ⋎ ∼(x ⋏ y)) allowed.of_and, row (x ⋎ ∼y ⋎ ∼(x ⋏ y)) allowed.of_and,
      row (∼x ⋎ y ⋎ ∼(x ⋏ y)) allowed.of_and, row (∼x ⋎ ∼y ⋎ (x ⋏ y)) allowed.of_and]

/-- If `C` contradicts every disjunct, then it contradicts the disjunction. -/
theorem derives_by_cases {l : List (Formula p V)} (allowed : G.Allows (bigOr l)) (hC : G.Allows C)
    (each : ∀ A ∈ l, G.Derives n (A.and C).not) : G.Derives (n + l.length + 1) ((bigOr l).and C).not := by
  induction l using bigOr.induct with
  | case1 => exact .infer₀ ∼(.const false ⋏ x) hC hC
  | case2 A => exact (each A (by simp)).mono
  | case3 A B l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 each
    exact .infer₂ ∼(x ⋏ z) ∼(y ⋏ z) ∼((x ⋎ y) ⋏ z) allowed.of_or.1 allowed.of_or.2 hC
      first.mono (ih allowed.of_or.2 rest)

/-- If the Prover wins from a position, then the negation of that position is derivable. -/
theorem Proves.derives_not {P : Answers p V → Prop} (proves : G.Proves h P) (allowed : ∀ a ∈ Γ, G.Allows a.1)
    (short : Γ.length + h ≤ R) (excluded : ∀ α, (∀ a ∈ Γ, α a.1 = a.2) → ¬P α) :
    (G.widen R).Derives (R + 5 * h + 1) (conjunction Γ).not := by
  induction proves generalizing Γ with have hΓ : G.Position R Γ := ⟨allowed, by omega⟩
  | obvious always => exact (hΓ.derives_not fun α agree => excluded α agree (always α)).mono
  | @round h C P evident _ ih =>
    obtain ⟨literals, three⟩ := evident.position
    have clause : (G.widen R).Allows (bigOr (C.map signed)) :=
      allows_widen (.bigOr (k := 2) (List.forall_mem_map.2 fun a ha => (literals a ha).signed) (by grind))
    have answers (a) (ha : a ∈ C) :=
      ih a ha (Γ := a :: Γ) (List.forall_mem_cons.2 ⟨literals a ha, allowed⟩) (by grind) fun α agree hP =>
        excluded α (List.forall_mem_cons.1 agree).2 (hP (agree a (by simp)))
    exact .infer₂ (n := R + 5 * h + 4 + 1) x ∼(x ⋏ y) (∼y) clause hΓ.allows clause evident.derives
      ((derives_by_cases clause hΓ.allows (List.forall_mem_map.2 answers)).mono (by grind))

/-- What the Liar can be forced to affirm is derivable. -/
theorem Proves.derives (proves : G.Proves h fun α => α A = true) (allowed : G.Allows A) :
    (G.widen (h + 1)).Derives (6 * h + 3) A := by
  have hA : (G.widen (h + 1)).Allows A := allows_widen allowed
  exact (Derives.infer₁ ∼(∼x ⋏ .const true) x hA hA hA
    (proves.derives_not (R := h + 1) (Γ := [(A, false)]) (by simpa using allowed) (by grind) (by simp))).mono

end Game

/-- **A strategy with `h` rounds and questions of size 2^σ gives a derivation of size 2^O(h + σ).** The depth grows by
a constant, and there are MOD gates only if the questions have them. -/
theorem derivation_of_strategy {F : System p} (hF : F.Complete) :
    ∃ c, ∀ (V : Type) (G : Game p V) h A, G.Allows A → G.Proves h (fun α => α A = true) →
      ∃ lines, Derivation (F.Infers G.Given) lines ∧ A ∈ lines ∧ (∀ B ∈ lines, B.depth ≤ G.depth + c) ∧
        (∀ B ∈ lines, G.gates ∨ B.ModFree) ∧ proofSize lines ≤ 2 ^ (c * (h + G.logSize + 1)) := by
  obtain ⟨c, imitates⟩ := imitates_rules hF
  refine ⟨6 * c + 13, fun V G h A allowed proves => ?_⟩
  obtain ⟨lines, derivation, mem, length, within⟩ := imitates V _ _ A (proves.derives allowed)
  dsimp only at within
  refine ⟨lines, derivation, mem, fun B hB => (within B hB).depth_le.trans (by omega),
    fun B hB => (within B hB).modFree, ?_⟩
  calc proofSize lines ≤ lines.length * 2 ^ (G.logSize + (h + 1) + 5 + 2 * c) := proofSize_le within
    _ ≤ (2 ^ (c + 2)) ^ (6 * h + 3) * 2 ^ (G.logSize + (h + 1) + 5 + 2 * c) :=
        Nat.mul_le_mul_right _ (length.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ ≤ 2 ^ ((6 * c + 13) * (h + G.logSize + 1)) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by linarith [Nat.zero_le (c * G.logSize), Nat.zero_le (c + G.logSize * 12)])

/-- In a game that allows the formulas, the Prover can force every consequence of the given ones. -/
theorem Game.proves_of_entails {G : Game p V} {Γ : List (Formula p V)} {A : Formula p V} (noGates : ¬G.gates)
    (allowed : ∀ B ∈ A :: Γ, G.Allows B) (given : ∀ B ∈ Γ, G.Given B) (entails : Entails Γ A) :
    ∃ h, G.Proves h fun α => α A = true := by
  have evaluate {B} (hB : G.Allows B) : G.Proves (4 * B.size) fun α => α B = B.eval fun v => α (.var v) := by
    have modFree := hB.modFree.resolve_left noGates
    have same : B.subst .var = B := by
      clear hB
      induction B <;> grind [Formula.subst, Formula.ModFree]
    simpa only [same] using Game.proves_subst (G := G) .var modFree (by rwa [same])
  obtain ⟨hA, hΓ⟩ := List.forall_mem_cons.1 allowed
  obtain ⟨h, premises⟩ : ∃ h, G.Proves h fun α => ∀ B ∈ Γ, (B.eval fun v => α (.var v)) = true := by
    clear allowed entails
    induction Γ with
    | nil => exact ⟨0, .obvious (by simp)⟩
    | cons B Γ ih =>
      rw [List.forall_mem_cons] at given hΓ
      obtain ⟨h, rest⟩ := ih given.2 hΓ.2
      exact ⟨_, (rest.and ((evaluate hΓ.1).and (Game.proves_given hΓ.1 (.inl given.1)))).imp (by grind) le_rfl⟩
  exact ⟨_, (premises.and (evaluate hA)).imp (fun α both => both.2.trans (entails _ both.1)) le_rfl⟩

end FregeModP.UpperBounds
