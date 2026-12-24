import SumsOfProducts.Messages
import SumsOfProducts.NormalForm.BranchingPrograms

/-!
# From messages to a protocol, and from a protocol to disjoint products

Each transcript gives one product, in which each player's factor checks that player's lines. Only the true transcript
passes all the checks.
-/

noncomputable section

namespace SumsOfProducts

variable {P V : Type}

/-- Every announced bit is computed from the speaker's view by a function in `C`. -/
def Protocol.Uses (C : Set (V → 𝔽₂)) : (Protocol fun _ : P => V) → Prop
  | answer _ => True
  | announce _ bit next => bit ∈ C ∧ ∀ b, (next b).Uses C

/-- Messages that determine `f` make up a protocol for `f`. The tree is built from the last message backwards. -/
theorem Extends.exists_protocol {Ω : Type} [Nonempty Ω] {c u m h : ℕ} {W : P → Space Ω} {𝒦 : Set (Ω → 𝔽₂)} {f : Ω → 𝔽₂}
    (talk : Extends c u m (Set.range W) ∅ h 𝒦) (determines : f ∈ 𝒟 𝒦) (view : P → Ω → V) (C : Set (V → 𝔽₂))
    (canSpeak : ∀ a 𝒦 ω₀, ∀ q ∈ computed c u m 𝒦 (W a), ∃ g ∈ C, ∀ ω, (∀ k ∈ 𝒦, k ω = k ω₀) → q ω = g (view a ω)) :
    ∃ π : Protocol fun _ : P => V, π.Uses C ∧ π.cost ≤ h ∧ ∀ ω, π.run (fun a => view a ω) = f ω := by
  -- `Finishes 𝒦 n ω₀`: after the messages `𝒦` of the input `ω₀`, the players can finish with `n` more bits.
  let Finishes (𝒦 : Set (Ω → 𝔽₂)) (n : ℕ) (ω₀ : Ω) := ∃ π : Protocol fun _ : P => V,
    π.Uses C ∧ π.cost ≤ n ∧ ∀ ω, (∀ k ∈ 𝒦, k ω = k ω₀) → π.run (fun a => view a ω) = f ω
  suffices backwards : ∀ n, (∀ ω₀, Finishes 𝒦 n ω₀) → ∀ ω₀, Finishes ∅ (h + n) ω₀ by
    obtain ⟨π, uses, cost, correct⟩ := backwards 0
      (fun ω₀ => ⟨.answer (f ω₀), trivial, le_rfl, fun ω same => (determines ω ω₀ same).symm⟩) (Classical.arbitrary Ω)
    exact ⟨π, uses, cost, fun ω => correct ω (by simp)⟩
  clear determines
  induction talk with
  | refl => exact fun n finishes ω₀ => (finishes ω₀).imp fun π h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩
  | @announce h 𝒦 _ q _ speaker known ih =>
    intro n finishes
    rw [add_assoc, add_comm 1]
    refine ih (n + 1) fun ω₀ => ?_
    obtain ⟨a, rfl⟩ := speaker
    obtain ⟨g, allowed, agrees⟩ := canSpeak a 𝒦 ω₀ q known
    have branch (b : 𝔽₂) : ∃ π : Protocol fun _ : P => V, π.Uses C ∧ π.cost ≤ n ∧
        ∀ ω, (∀ k ∈ 𝒦, k ω = k ω₀) → q ω = b → π.run (fun a => view a ω) = f ω := by
      by_cases occurs : ∃ ω, (∀ k ∈ 𝒦, k ω = k ω₀) ∧ q ω = b
      · obtain ⟨ω₁, same₁, rfl⟩ := occurs
        refine (finishes ω₁).imp fun π h => ⟨h.1, h.2.1, fun ω same eq => h.2.2 ω ?_⟩
        rintro k (rfl | hk)
        exacts [eq, (same k hk).trans (same₁ k hk).symm]
      · exact ⟨.answer 0, trivial, n.zero_le, fun ω same eq => absurd ⟨ω, same, eq⟩ occurs⟩
    choose next uses cost correct using branch
    exact ⟨.announce a g next, ⟨allowed, uses⟩, Nat.succ_le_succ (max_le (cost 0) (cost 1)),
      fun ω same => correct _ ω same (agrees ω same)⟩

namespace Protocol

/-- The same protocol for players who first apply `g` to what they see. -/
def comap {V' : Type} (g : V' → V) : (Protocol fun _ : P => V) → Protocol fun _ : P => V'
  | answer b => answer b
  | announce a bit next => announce a (bit ∘ g) fun b => (next b).comap g

theorem cost_comap {V' : Type} (π : Protocol fun _ : P => V) (g : V' → V) : (π.comap g).cost = π.cost := by
  induction π with
  | answer b => rfl
  | announce a bit next ih => simp only [comap, cost, ih]

theorem run_comap {V' : Type} (π : Protocol fun _ : P => V) (g : V' → V) (view : P → V') :
    (π.comap g).run view = π.run fun a => g (view a) := by
  induction π with
  | answer b => rfl
  | announce a bit next ih => exact ih _

variable [DecidableEq P]

/-- The factor of the player `a` for the transcript `μ`. It checks that player's lines and that the answer is `1`. A
conversation that ends early is filled up with zeros. -/
def factor : (Protocol fun _ : P => V) → (h : ℕ) → (μ : Fin h → 𝔽₂) → (a : P) → V → 𝔽₂
  | answer b, _, μ, _ => fun _ => if μ = 0 then b else 0
  | announce _ _ _, 0, _, _ => 0
  | announce speaker bit next, h + 1, μ, a =>
    (if a = speaker then bit + fun _ => μ 0 + 1 else 1) * (next (μ 0)).factor h (Fin.tail μ) a

/-- The product for the true transcript is the answer, and all the others vanish. -/
theorem exists_transcript [Fintype P] [Nonempty P] (π : Protocol fun _ : P => V) {h : ℕ} (short : π.cost ≤ h)
    (view : P → V) :
    ∃ transcript, ∀ μ, ∏ a, π.factor h μ a (view a) = if μ = transcript then π.run view else 0 := by
  induction π generalizing h with
  | answer b =>
    have power (b : 𝔽₂) : ∏ _ : P, b = b := by
      obtain rfl | rfl := bit_cases b
      exacts [Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary P)) rfl, Finset.prod_const_one]
    exact ⟨0, fun μ => by simp only [factor, run, power]⟩
  | announce speaker bit next ih =>
    rw [cost] at short
    obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    obtain ⟨rest, eq⟩ := ih (bit (view speaker)) (h := h) <| by
      obtain e | e := bit_cases (bit (view speaker)) <;> rw [e] <;> omega
    refine ⟨Fin.cons (bit (view speaker)) rest, fun μ => ?_⟩
    have test : ∀ a b : 𝔽₂, a + (b + 1) = if b = a then 1 else 0 := by decide
    have lines : μ = Fin.cons (bit (view speaker)) rest ↔ μ 0 = bit (view speaker) ∧ Fin.tail μ = rest :=
      ⟨by rintro rfl; simp, fun ⟨head, tail⟩ => by rw [← head, ← tail, Fin.cons_self_tail]⟩
    simp only [factor, run, Pi.mul_apply, Finset.prod_mul_distrib, lines]
    rw [Finset.prod_eq_single speaker (fun a _ other => by simp [other]) (by simp), ite_eq_left rfl, Pi.add_apply, test]
    by_cases first : μ 0 = bit (view speaker) <;> simp [first, eq]

theorem isNodeSum_factor {X : Type} {S : ℕ} {π : Protocol fun _ : P => X → 𝔽₂} (uses : π.Uses {g | IsNodeSum S g})
    (h : ℕ) (μ : Fin h → 𝔽₂) (a : P) : IsNodeSum (h * S) (π.factor h μ a) := by
  induction π generalizing h with
  | answer b => rw [factor]; exact .const _
  | announce speaker bit next ih =>
    obtain _ | h := h
    · exact .const 0
    rw [factor, Nat.succ_mul, add_comm (h * S)]
    refine .mul ?_ (ih _ (uses.2 _) _ _)
    split_ifs
    exacts [IsNodeSum.add (T := 0) uses.1 (.const _), .const 1]

end Protocol

end SumsOfProducts
