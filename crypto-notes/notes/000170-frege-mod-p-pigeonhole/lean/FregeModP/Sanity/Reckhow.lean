import FregeModP.UpperBounds
/-!
# For one modulus, the choice of rules does not matter

`Incomparable` denies a simulation, which would say little if `Simulates` were too demanding. It is not, for it
satisfies Reckhow's theorem: a complete system simulates every system of the same modulus. With the MOD_p axioms, a
complete system derives every sound rule, also one with MOD gates. Each use of a rule is replaced by an instance of one
fixed derivation of that rule.
-/
namespace FregeModP
open ProofSystems UpperBounds Formula
variable {p : ℕ} {U V : Type} {F G : System p} {σ d : ℕ}

/-! ## Completeness for formulas with MOD gates -/

theorem within_of_mod {gates : Prop} {r r' : ZMod p} {args args' : List (Formula p V)}
    (h : Within gates σ d (.mod r args)) (fewer : args'.Sublist args) :
    Within gates σ d (.mod r' args') ∧ ∀ A ∈ args, Within gates σ d A := by
  obtain ⟨small, shallow, allowed⟩ := h
  replace allowed : gates := allowed.resolve_right (by simp [ModFree])
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by rw [depth] at shallow; omega⟩
  rw [depth_mod_le] at shallow
  rw [size] at small
  have := (fewer.map size).sum_le_sum fun _ _ => Nat.zero_le _
  refine ⟨⟨by rw [size]; omega, depth_mod_le.2 fun A hA => shallow A (fewer.subset hA), .inl allowed⟩, fun A hA => ?_⟩
  have := le_sum_map size hA
  exact ⟨by omega, (shallow A hA).trans d.le_succ, .inl allowed⟩

/-- The Prover can hold the Liar to the true value of any formula. -/
theorem proves_eval {G : Game p V} (hσ : σ + 46 ≤ G.logSize) (hd : d + 23 ≤ G.depth) {B : Formula p V}
    (small : Within G.gates σ d B) : ∃ h, G.Proves h fun α => α B = B.eval fun v => α (.var v) := by
  induction B with
  | var v => exact ⟨0, .obvious fun _ => by rw [eval]⟩
  | const b => exact ⟨1, (Game.proves_const b).imp fun _ h => by rwa [eval]⟩
  | not A ih =>
    obtain ⟨_, ih⟩ := ih small.of_not
    exact ⟨_, ((Game.proves_not small.mono).and ih).imp (fun α h => by rw [eval, h.1, h.2]) le_rfl⟩
  | or A B ihA ihB =>
    obtain ⟨⟨_, ihA⟩, _, ihB⟩ := And.intro (ihA small.of_or.1) (ihB small.of_or.2)
    exact ⟨_, ((Game.proves_or small.mono).and (ihA.and ihB)).imp (fun α h => by rw [eval, h.1, h.2.1, h.2.2]) le_rfl⟩
  | and A B ihA ihB =>
    obtain ⟨⟨_, ihA⟩, _, ihB⟩ := And.intro (ihA small.of_and.1) (ihB small.of_and.2)
    exact ⟨_, ((Game.proves_and small.mono).and (ihA.and ihB)).imp (fun α h => by rw [eval, h.1, h.2.1, h.2.2]) le_rfl⟩
  | mod r args ih =>
    induction args using List.reverseRecOn generalizing r with
    | nil =>
      obtain rfl | ne := eq_or_ne r 0
      · exact ⟨_, (Game.proves_given small.mono (.inr .zero)).imp (by simp [eval]) le_rfl⟩
      · exact ⟨_, ((Game.proves_given small.not.mono (.inr (.nonzero r ne))).and
          (Game.proves_not small.not.mono)).imp (fun α h => by simpa [eval, ne.symm, h.1] using h.2) le_rfl⟩
    | append_singleton args A shorter =>
      have prefixes (r') := (within_of_mod (r' := r') small (List.sublist_append_left args [A])).1
      have last := (within_of_mod (r' := r) small (.refl _)).2 A (by simp)
      obtain ⟨_, same⟩ := shorter r (fun B hB => ih B (by simp [hB])) (prefixes r)
      obtain ⟨_, less⟩ := shorter (r - 1) (fun B hB => ih B (by simp [hB])) (prefixes _)
      obtain ⟨_, value⟩ := ih A (by simp) last
      refine ⟨_, ((Game.proves_mod small prefixes last hσ hd).and (same.and (less.and value))).imp ?_ le_rfl⟩
      rintro α ⟨step, same, less, value⟩
      rw [step, same, less, value]
      cases h : A.eval fun v => α (.var v) <;> simp [eval, h, eq_sub_iff_add_eq]

/-- **A complete system derives every consequence, also among formulas with MOD gates.** -/
theorem System.Complete.derives (complete : F.Complete) {Γ : List (Formula p V)} {A : Formula p V}
    (entails : Entails Γ A) : ∃ lines, Derivation (F.Infers (· ∈ Γ)) lines ∧ A ∈ lines := by
  obtain ⟨c, translate⟩ := derivation_of_strategy complete
  have small (B) (hB : B ∈ A :: Γ) : Within True (proofSize (A :: Γ)) ((A :: Γ).map depth).sum B :=
    ⟨(le_sum_map size hB).trans Nat.lt_two_pow_self.le, le_sum_map depth hB, .inl trivial⟩
  generalize proofSize (A :: Γ) = σ, ((A :: Γ).map depth).sum = d at small
  let game : Game p V := ⟨(· ∈ Γ), True, σ + 46, d + 23⟩
  have allowed (B) (hB : B ∈ A :: Γ) : game.Allows B := (small B hB).mono (σ' := σ + 46) (d' := d + 23)
  have evaluate (B) (hB : B ∈ A :: Γ) := proves_eval (G := game) le_rfl le_rfl (small B hB)
  have premises (Δ) (sub : Δ ⊆ Γ) : ∃ h, game.Proves h fun α => ∀ B ∈ Δ, (B.eval fun v => α (.var v)) = true := by
    induction Δ with
    | nil => exact ⟨0, .obvious (by simp)⟩
    | cons B Δ ih =>
      obtain ⟨mem, sub⟩ := List.cons_subset.1 sub
      obtain ⟨⟨_, rest⟩, _, value⟩ := And.intro (ih sub) (evaluate B (.tail _ mem))
      exact ⟨_, (rest.and (value.and (Game.proves_given (allowed B (.tail _ mem)) (.inl mem)))).imp (by grind) le_rfl⟩
  obtain ⟨⟨_, given⟩, _, value⟩ := And.intro (premises Γ (List.Subset.refl _)) (evaluate A (.head _))
  obtain ⟨lines, derivation, mem, -⟩ := translate V game _ A (allowed A (.head _))
    ((given.and value).imp (fun α both => both.2.trans (entails _ both.1)) le_rfl)
  exact ⟨lines, derivation, mem⟩

/-! ## Instances of a fixed derivation -/

theorem within_subst {τ : U → Formula p V} (h : ∀ u, Within True σ d (τ u)) (θ : Formula p U) :
    Within True (σ + 2 * θ.size) (d + θ.size) (θ.subst τ) := by
  have one : 1 ≤ 2 ^ σ := Nat.one_le_two_pow
  suffices (θ.subst τ).size ≤ θ.size * 2 ^ σ ∧ (θ.subst τ).depth ≤ d + θ.size from
    ⟨this.1.trans (by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))),
      this.2, .inl trivial⟩
  induction θ with
  | var u => simpa [subst, size] using ⟨(h u).size_le, (h u).depth_le.trans d.le_succ⟩
  | mod r args ih =>
    rw [subst, size, size, ← add_assoc, depth_mod_le, add_mul, List.map_map, ← List.sum_map_mul_right]
    refine ⟨Nat.add_le_add (List.sum_le_sum fun A hA => (ih A hA).1) (by omega), List.forall_mem_map.2 fun A hA => ?_⟩
    exact (ih A hA).2.trans (Nat.add_le_add_left (le_sum_map size hA) d)
  | const b => simpa [subst, size, depth] using one
  | not A ih =>
    simp only [subst, size, depth, add_mul]
    omega
  | or A B ihA ihB | and A B ihA ihB =>
    simp only [subst, size, depth, add_mul]
    refine ⟨by omega, max_le ?_ ?_⟩ <;> split <;> omega

/-- A formula that exceeds the bounds on size and depth is not part of any line within them. So a substitution may as
well use the constant 0 in its place. -/
theorem exists_subst_within (k d : ℕ) (σ : ℕ → Formula p V) :
    ∃ τ : ℕ → Formula p V, (∀ i, Within True k d (τ i)) ∧
      ∀ θ : Formula p ℕ, Within True k d (θ.subst σ) → θ.subst τ = θ.subst σ := by
  classical
  refine ⟨fun i => if Within True k d (σ i) then σ i else const false, fun i => ?_, fun θ within => ?_⟩
  · by_cases h : Within True k d (σ i) <;> simp [h, Within.const]
  induction θ with simp only [subst] at within ⊢
  | var i => exact ite_eq_left within
  | not A ih => rw [ih within.of_not]
  | or A B ihA ihB => rw [ihA within.of_or.1, ihB within.of_or.2]
  | and A B ihA ihB => rw [ihA within.of_and.1, ihB within.of_and.2]
  | mod r args ih =>
    exact congrArg _ (List.map_congr_left fun A hA =>
      ih A hA ((within_of_mod (r' := r) within (.refl _)).2 _ (List.mem_map_of_mem hA)))

variable (complete : F.Complete)
include complete

/-- A derivation in `G` can be filled out to one in `F`. The number of lines and their sizes grow by constant factors,
and the depth by a constant. -/
theorem System.Complete.imitates (G : System p) : ∃ c, ∀ {V : Type} {H : Formula p V → Prop} {k d lines},
    Derivation (G.Infers H) lines → (∀ A ∈ lines, Within True k d A) →
      ∃ new, Derivation (F.Infers H) new ∧ lines ⊆ new ∧ new.length ≤ lines.length * (c + 1) ∧
        ∀ A ∈ new, Within True (k + 2 * c) (d + c) A := by
  choose proof derives concludes using fun r : Rule p => complete.derives r.sound
  obtain ⟨c, small⟩ : ∃ c, ∀ r ∈ G, proofSize (proof r) ≤ c := ⟨_, fun r => le_sum_map (proofSize ∘ proof)⟩
  refine ⟨c, fun {V H k d lines} derivation within => ?_⟩
  induction derivation with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons earlier premises A _ infers derived ih =>
    rw [List.forall_mem_cons] at within
    obtain ⟨old, hold, contains, short, bounded⟩ := ih within.2
    rw [List.length_cons, Nat.succ_mul]
    cases infers with
    | hypothesis h =>
      exact ⟨A :: old, hold.cons (.hypothesis h) (by simp), List.cons_subset_cons A contains,
        Nat.add_le_add short c.succ_pos, List.forall_mem_cons.2 ⟨within.1.mono, bounded⟩⟩
    | modAxiom h =>
      exact ⟨A :: old, hold.cons (.modAxiom h) (by simp), List.cons_subset_cons A contains,
        Nat.add_le_add short c.succ_pos, List.forall_mem_cons.2 ⟨within.1.mono, bounded⟩⟩
    | @rule r σ hr =>
      obtain ⟨τ, allowed, same⟩ := exists_subst_within k d σ
      refine ⟨_, derivation_subst (derives r) τ hold fun B hB => ?_, ?_, ?_, ?_⟩
      · have premise := derived (List.mem_map_of_mem hB)
        exact same B (within.2 _ premise) ▸ contains premise
      · refine List.cons_subset.2 ⟨List.mem_append_left _ ?_, List.subset_append_of_subset_right _ contains⟩
        exact List.mem_map.2 ⟨_, concludes r, same _ within.1⟩
      · have := (length_le_proofSize _).trans (small r hr)
        rw [List.length_append, List.length_map]
        omega
      · refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun B hB => ?_, bounded⟩
        have := (le_sum_map size hB).trans (small r hr)
        exact (within_subst allowed B).mono

/-- **Reckhow's theorem, in constant depth.** So the failure of simulation in `Incomparable` comes from the moduli, and
not from the rules. -/
theorem simulates_of_complete : F.Simulates G := by
  obtain ⟨c, imitates⟩ := complete.imitates G
  obtain ⟨e, polynomial⟩ := two_pow_le_polynomial (3 * c + 1) 2
  refine fun d => ⟨d + c, e, fun V Φ S ⟨lines, ⟨derivation, false_mem, shallow⟩, small⟩ => ?_⟩
  obtain ⟨k, hk, bound⟩ := polynomial S
  replace small := small.trans hk
  obtain ⟨new, derivation, contains, short, within⟩ :=
    imitates derivation fun A hA => ⟨(le_sum_map size hA).trans small, shallow A hA, .inl trivial⟩
  refine ⟨new, ⟨derivation, contains false_mem, fun A hA => (within A hA).depth_le⟩, ?_⟩
  calc proofSize new ≤ 2 ^ k * 2 ^ c * 2 ^ (k + 2 * c) := by
        grw [proofSize_le within, short, length_le_proofSize, small, show c + 1 ≤ 2 ^ c from c.lt_two_pow_self]
    _ ≤ 2 ^ ((3 * c + 1) * (2 * k + 1)) := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by linarith [(c * k).zero_le])
    _ ≤ (S + Φ.size) ^ e + e := bound.trans (by gcongr; omega)

end FregeModP
