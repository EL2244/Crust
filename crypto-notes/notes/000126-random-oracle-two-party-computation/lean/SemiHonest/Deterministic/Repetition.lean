import SemiHonest.Deterministic.Rehearsal.Goal
import SemiHonest.Deterministic.Trees

/-!
# Repeating the step

Count the pairs of cells in the remaining rectangle that hold different values, and weight each cell by the number of these
pairs that include it. A pair survives a step only if both of its cells are in the parties' piece. So if no piece has more than a
fraction `1 - τ` of the weight, the count shrinks by that factor, and it is soon down to zero.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Communication.Protocol

variable {X Y O : Type} {dom : Set (X × Y)} {f : X → Y → O} {bits : ℕ} {τ δ : ℝ}

/-- A public-coin protocol that computes `f` for every outcome of the coins, and rarely separates any two adjacent cells. -/
structure CutsUp (dom : Set (X × Y)) (f : X → Y → O) (bits : ℕ) (δ : ℝ) (μ : Law (Tree X Y O)) : Prop where
  cost : ∀ T ∈ μ.support, T.cost ≤ bits
  computes : ∀ T ∈ μ.support, ∀ e ∈ dom, T.run e.1 e.2 = f e.1 e.2
  separates : ∀ i e e', Adjacent dom f i e e' → μ.pr (Separates · e e') ≤ δ

/-! ## One protocol after another -/

/-- Run a tree, and then a public-coin protocol that depends on its transcript. -/
def graft : Tree X Y Unit → (List Bool → Law (Tree X Y O)) → Law (Tree X Y O)
  | .output _, rest => rest []
  | .alice bit next, rest => (Law.pi fun b => graft (next b) fun w => rest (b :: w)).map (.alice bit)
  | .bob bit next, rest => (Law.pi fun b => graft (next b) fun w => rest (b :: w)).map (.bob bit)

variable {T : Tree X Y Unit} {rest : List Bool → Law (Tree X Y O)} {S : Tree X Y O}

theorem cost_graft {c : ℕ} (h : ∀ w, ∀ S ∈ (rest w).support, S.cost ≤ c) (mem : S ∈ (graft T rest).support) :
    S.cost ≤ T.cost + c := by
  induction T generalizing rest S with
  | output => simpa [cost] using h [] S mem
  | alice _ _ ih | bob _ _ ih =>
    simp only [graft, Law.mem_support_map, Law.mem_support_pi] at mem
    obtain ⟨next, mem, rfl⟩ := mem
    have each (b) := ih b (fun w => h (b :: w)) (mem b)
    have := each false
    have := each true
    simp only [cost]
    omega

theorem run_graft (x : X) (y : Y) (mem : S ∈ (graft T rest).support) :
    ∃ S' ∈ (rest (T.transcript x y)).support, S.run x y = S'.run x y := by
  induction T generalizing rest S with
  | output => exact ⟨S, mem, rfl⟩
  | alice bit _ ih =>
    simp only [graft, Law.mem_support_map, Law.mem_support_pi] at mem
    obtain ⟨next, mem, rfl⟩ := mem
    exact ih (bit x) (rest := fun w => rest (bit x :: w)) (S := next (bit x)) (mem (bit x))
  | bob bit _ ih =>
    simp only [graft, Law.mem_support_map, Law.mem_support_pi] at mem
    obtain ⟨next, mem, rfl⟩ := mem
    exact ih (bit y) (rest := fun w => rest (bit y :: w)) (S := next (bit y)) (mem (bit y))

theorem pr_separates_graft {e e' : X × Y} (same : T.transcript e.1 e.2 = T.transcript e'.1 e'.2) :
    (graft T rest).pr (Separates · e e') = (rest (T.transcript e.1 e.2)).pr (Separates · e e') := by
  induction T generalizing rest with
  | output => rfl
  | alice bit next ih | bob bit next ih =>
    obtain ⟨first, later⟩ := List.cons.inj same
    rw [← first] at later
    refine Eq.trans ?_ ((Law.pr_pi_apply (fun b => graft (next b) fun w => rest (b :: w)) _ _).trans (ih _ later))
    exact Law.pr_congr (Law.pi _) fun S => by simp [Separates, transcript, ← first]

/-! ## The count of pairs -/

variable (f) in
/-- The ordered pairs of cells of `E` that hold different values. -/
def conflicts (E : Finset (X × Y)) : Finset ((X × Y) × X × Y) := {p ∈ E ×ˢ E | f p.1.1 p.1.2 ≠ f p.2.1 p.2.2}

theorem mem_conflicts {E : Finset (X × Y)} {p} : p ∈ conflicts f E ↔ p.1 ∈ E ∧ p.2 ∈ E ∧ f p.1.1 p.1.2 ≠ f p.2.1 p.2.2 := by
  simp [conflicts, and_assoc]

/-- No value has more than half of the weight, since a pair that starts with it does not end with it. -/
theorem pr_value_le {E : Finset (X × Y)} (h : (conflicts f E).Nonempty) (o : O) :
    ((unifOn _ h).pr fun p => f p.1.1 p.1.2 = o) ≤ 1 / 2 := by
  suffices ((unifOn _ h).pr fun p => f p.1.1 p.1.2 = o) ≤ (unifOn _ h).pr fun p => ¬f p.1.1 p.1.2 = o by
    rw [Law.pr_not] at this; linarith
  rw [pr_unifOn, pr_unifOn]
  gcongr (Nat.cast ?_) / _
  refine card_le_card_of_injOn Prod.swap (fun p hp => ?_) Prod.swap_injective.injOn
  simp only [coe_filter, Set.mem_ofPred_eq, mem_conflicts, Prod.fst_swap, Prod.snd_swap] at hp ⊢
  grind

/-- After `ℓ` steps, the count has shrunk by the factor `(1 - τ) ^ ℓ`. -/
theorem exists_cutsUp [Nonempty O] (τ_le : τ ≤ 1) (δ_nonneg : 0 ≤ δ)
    (step : ∀ ρ : Law (X × Y), (∀ e ∈ ρ.support, e ∈ dom) → (∀ o, (ρ.pr fun e => f e.1 e.2 = o) ≤ 1 / 2) →
      ∃ μ, IsStep dom f ρ bits τ δ μ)
    (ℓ : ℕ) (E : Finset (X × Y)) (sub : ∀ e ∈ E, e ∈ dom) (few : #(conflicts f E) * (1 - τ) ^ ℓ < 1) :
    ∃ μ, CutsUp E f (ℓ * bits) (ℓ * δ) μ := by
  have constant (ℓ : ℕ) (E) (none : ¬(conflicts f E).Nonempty) : ∃ μ, CutsUp E f (ℓ * bits) (ℓ * δ) μ := by
    obtain ⟨o, ho⟩ : ∃ o, ∀ e ∈ E, o = f e.1 e.2 := by
      obtain rfl | ⟨e, he⟩ := Finset.eq_empty_or_nonempty E
      · simp
      · exact ⟨f e.1 e.2, fun e' he' => not_not.1 fun ne => none ⟨(e, e'), mem_conflicts.2 ⟨he, he', ne⟩⟩⟩
    refine ⟨.pure (.output o), by simp [cost], fun T mem => ?_, fun i e e' _ => ?_⟩
    · obtain rfl : T = .output o := by simpa using mem
      exact ho
    · simp [Law.pr_pure, Separates, transcript]; positivity
  induction ℓ generalizing E with
  | zero => exact constant 0 E (by simpa using few)
  | succ ℓ ih =>
    by_cases some : (conflicts f E).Nonempty
    swap; exact constant _ E some
    obtain ⟨μ, cost, balanced, separates⟩ := step ((unifOn _ some).map Prod.fst) (fun e he => by
      obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 he
      exact sub _ (mem_conflicts.1 (by simpa using hp)).1) (pr_value_le some)
    let piece (T : Tree X Y Unit) (w) := {e ∈ E | T.transcript e.1 e.2 = w}
    have shrinks (T) (hT : T ∈ μ.support) (w) : (#(conflicts f (piece T w)) : ℝ) ≤ (1 - τ) * #(conflicts f E) := by
      have := balanced T hT w
      rw [Law.pr_map, pr_unifOn, div_le_iff₀ (by exact_mod_cast some.card_pos)] at this
      refine le_trans (Nat.cast_le.2 (card_le_card fun p => ?_)) this
      simp only [mem_conflicts, piece, mem_filter]
      tauto
    have later (T) (w) (hT : T ∈ μ.support) : ∃ ν, CutsUp (piece T w) f (ℓ * bits) (ℓ * δ) ν := by
      refine ih (piece T w) (fun e he => sub e (mem_filter.1 he).1) ?_
      have := sub_nonneg.2 τ_le
      grw [shrinks T hT w]
      linear_combination few
    have : Nonempty (Tree X Y O) := ‹Nonempty O›.map .output
    choose! rest good using later
    refine ⟨μ.bind fun T => graft T (rest T), fun S mem => ?_, fun S mem e he => ?_, fun i e e' adjacent => ?_⟩
    · obtain ⟨T, hT, mem⟩ := Law.mem_support_bind.1 mem
      have := cost_graft (fun w => (good T w hT).cost) mem
      have := cost T hT
      rw [Nat.succ_mul]
      omega
    · obtain ⟨T, hT, mem⟩ := Law.mem_support_bind.1 mem
      obtain ⟨S', mem, same⟩ := run_graft e.1 e.2 mem
      exact same.trans ((good T _ hT).computes S' mem e (mem_filter.2 ⟨he, rfl⟩))
    · have now := separates i e e' ⟨sub _ adjacent.left, sub _ adjacent.right, adjacent.input, adjacent.value⟩
      have : 0 ≤ ℓ * δ := by positivity
      trans μ.ex fun T => ℓ * δ + if T.transcript e.1 e.2 ≠ T.transcript e'.1 e'.2 then 1 else 0
      · refine (Law.pr_bind ..).le.trans (μ.ex_mono_support fun T hT => ?_)
        by_cases same : T.transcript e.1 e.2 = T.transcript e'.1 e'.2
        · rw [pr_separates_graft same, ite_eq_right (not_not.2 same), add_zero]
          exact (good T _ hT).separates i e e'
            ⟨mem_filter.2 ⟨adjacent.left, rfl⟩, mem_filter.2 ⟨adjacent.right, same.symm⟩, adjacent.input, adjacent.value⟩
        · rw [ite_eq_left same]
          exact (Law.pr_le_one _ _).trans (by linarith)
      · rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
        push_cast
        linarith

end SemiHonest.Deterministic
