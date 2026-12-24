import ManyRounds.Hint.Receiver.Decides

/-! # Reachability in a small graph

This is the one computation of the receiver that takes more than a constant number of steps. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical
open Relation (ReflTransGen)

variable {B c e : ℕ} {Ω α ι : Type} [Bits α] [IsBase B]

/-- There is a path of at most n edges from s to v. -/
def ReachableIn (edge : ι → ι → Prop) (s : ι) : ℕ → ι → Prop
  | 0, v => s = v
  | n + 1, v => ReachableIn edge s n v ∨ ∃ w, ReachableIn edge s n w ∧ edge w v

/-- Until every reachable vertex has been found, each step finds another. -/
theorem reachableIn_card_iff [Fintype ι] {edge : ι → ι → Prop} {s v : ι} :
    ReachableIn edge s (Fintype.card ι + 1) v ↔ ReflTransGen edge s v := by
  have sound (n : ℕ) : ∀ v, ReachableIn edge s n v → ReflTransGen edge s v := by
    induction n with
    | zero => rintro _ ⟨⟩; rfl
    | succ n ih => exact fun v h => Or.elim h (ih v) fun ⟨w, hw, step⟩ => (ih w hw).tail step
  have starts (n : ℕ) : ReachableIn edge s n s := by
    induction n with
    | zero => exact rfl
    | succ n ih => exact Or.inl ih
  have grows (n : ℕ) : (∀ v, ReflTransGen edge s v → ReachableIn edge s n v) ∨
      n ≤ #(univ.filter (ReachableIn edge s n)) := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with all | many
      · exact .inl fun v h => Or.inl (all v h)
      refine (Nat.lt_or_ge _ (n + 1)).imp_left fun few v h => Or.inl ?_
      have same : univ.filter (ReachableIn edge s n) = univ.filter (ReachableIn edge s (n + 1)) :=
        eq_of_subset_of_card_le (fun v hv => mem_filter.2 ⟨mem_univ _, Or.inl (mem_filter.1 hv).2⟩) (by omega)
      induction h with
      | refl => exact starts n
      | @tail w v _ step ih =>
        have next : v ∈ univ.filter (ReachableIn edge s (n + 1)) := mem_filter.2 ⟨mem_univ _, Or.inr ⟨w, ih, step⟩⟩
        rw [← same] at next
        exact (mem_filter.1 next).2
  exact ⟨sound _ v, (grows _).resolve_right (fun h => Nat.not_succ_le_self _ (h.trans (card_le_univ _))) v⟩

theorem Observer.Decides.reachable {O : Observer B Ω α} {edge : ι → ι → Ω → Prop} (edges : ∀ w v, O.Decides c (edge w v))
    [small : IsSmall B ι e] (s v : ι) : O.Decides (c + 3 * e + 20) fun ω => ReflTransGen (edge · · ω) s v := by
  have := small.finite
  let := Fintype.ofFinite ι
  -- One step is the work of an observer who also sees the vertices found so far.
  let O' : Observer B (Ω × (ι → F2)) (α × (ι → F2)) := ⟨fun p => O.good p.1, fun p => (O.sees p.1, p.2)⟩
  have found (v : ι) : O'.Decides 0 fun p => p.2 v = 1 := .seen (fun x => x.2 v) fun _ => (bitOf_bit_eq_one _).symm
  have edges' (w v : ι) : O'.Decides c fun p => edge w v p.1 :=
    let ⟨f, size, right⟩ := (edges w v).writes.computes
    ⟨⟨fun x => f x.1, size.comp_proj IsProj.id.fst, fun p good => right p.1 good⟩⟩
  have one_step : O'.Writes (c + 2 * e + 10) fun p v => bitOf (p.2 v = 1 ∨ ∃ w, p.2 w = 1 ∧ edge w v p.1) :=
    (Writes.table fun v => ((found v).or (Decides.any fun w => (found w).and (edges' w v))).writes).mono
  obtain ⟨step, step_size, step_right⟩ := one_step.computes
  have steps (n : ℕ) : Computes O.good (B ^ e + n * B ^ (c + 2 * e + 10)) O.sees
      fun ω v => bitOf (ReachableIn (edge · · ω) s n v) := by
    induction n with
    | zero => rw [Nat.zero_mul]; exact (Writes.table fun v => (const O (s = v)).writes).computes
    | succ n ih =>
      obtain ⟨f, size, right⟩ := ih
      refine ⟨_, (size.share step_size).mono (by rw [Nat.succ_mul n, Nat.add_assoc]), fun ω good => ?_⟩
      refine (step_right (ω, f (O.sees ω)) good).trans ?_
      simp only [right ω good, bitOf_eq_one, ReachableIn]
  obtain ⟨f, size, right⟩ := steps (Fintype.card ι + 1)
  refine ⟨⟨fun x => f x v, ((IsProj.apply (δ := fun _ => F2) v).comp_circ size).mono ?_, fun ω good => ?_⟩⟩
  · have many := Nat.mul_le_mul_right (B ^ (c + 2 * e + 10))
      (IsBase.add_le (IsSmall.card_le B ι) (IsBase.one_le (B := B) (e := 0)))
    rw [← Nat.pow_add] at many
    exact (IsBase.add_le le_rfl many).trans (IsBase.pow_le (by omega))
  · simp only [right ω good, reachableIn_card_iff]

end ManyRounds
