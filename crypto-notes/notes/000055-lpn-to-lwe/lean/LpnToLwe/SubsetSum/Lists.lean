import LpnToLwe.Errors.Tails
import LpnToLwe.SubsetSum.Planted
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# From a sparse secret to one choice from each list

The last step of Section 18.4. The columns of a hard system with a sparse binary secret and no errors are put into
lists. We condition on the event that no list holds two columns of the secret, and then make sure that each list holds
exactly one, in a uniform position.
-/

noncomputable section
namespace LpnToLwe
open Function Finset Matrix

variable {G Λ V κ Θ ι ι' : Type} [AddCommGroup G] [Finite G] [Fintype Λ] [AddCommGroup V] [Fintype V] [Fintype κ]
  [Fintype ι] [Fintype ι'] {Q S : ℕ} [NeZero Q] {ε δ : ℝ}

/-- Rotating each list makes the choices uniform. -/
theorem subsetSum_of_choices {ρ : Law Θ} {key : Θ → Λ → V}
    (h : planted ρ (fun θ (P : Λ × V → G) => ∑ l, P (l, key θ l)) ≋[S, ε] unif _) : subsetSum G Λ V ≋[S, ε] unif _ := by
  have rotated (t : Λ → V) : planted ρ (fun θ (P : Λ × V → G) => ∑ l, P (l, (key θ + t) l)) ≋[S, ε] unif _ :=
    h.planted_map (fun P c => P (c.1, c.2 - t c.1)) id (fun P => ⟨fun c => P (c.1, c.2 + t c.1), by simp⟩) surjective_id
      (by simp)
  refine (AffIndist.bind (unif (Λ → V)) rotated).congr ?_ (Law.bind_const _ _)
  simp only [subsetSum, planted]
  rw [Law.bind_comm]
  refine (Law.bind_congr ρ fun θ => ?_).trans (Law.bind_const ρ _)
  conv_rhs => rw [← law_add_left (key θ), law_bind]

/-- Let each list hold at most one column of the solution `s`. Position 0 of each list gets a zero column, and the same
uniform vector is added to all these columns of the list and to the right-hand side. The other positions are filled
with uniform columns. -/
theorem subsetSum_of_separated {ρ : Law Θ} {s : Θ → Finset κ}
    (h : planted ρ (fun θ (A : κ → G) => ∑ c ∈ s θ, A c) ≋[S, ε] unif _) {place : κ → Λ × V} (inj : Injective place)
    (free : ∀ c, (place c).2 ≠ 0) (apart : ∀ θ ∈ ρ.support, Set.InjOn (fun c => (place c).1) (s θ)) :
    subsetSum G Λ V ≋[S, ε] unif _ := by
  classical
  let key (θ) (l : Λ) : V := if h : ∃ c ∈ s θ, (place c).1 = l then (place h.choose).2 else 0
  let lists (U : Λ × V → G) (A : κ → G) := Function.extend place ((fun c => U ((place c).1, 0)) + A) U
  refine subsetSum_of_choices (key := key) (h.planted_reduce lists (fun U => ∑ l, U (l, 0))
    (fun U => .pi fun c => ?_) ?_ fun θ hθ U A => ?_)
  · simp only [lists, Function.extend, Pi.add_apply]
    split_ifs <;> fun_prop
  · conv_rhs => rw [← law_extend inj, law_prod]
    exact Law.bind_congr _ fun U => law_comp (law_add_left _) fun A => Function.extend place A U
  · rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    refine (sum_of_injOn _ (apart θ hθ) (fun _ _ => mem_coe.2 (mem_univ _)) (fun l _ hl => ?_) fun c hc => ?_).symm
    · rw [show key θ l = 0 from dite_eq_right hl, sub_eq_zero]
      exact extend_apply' _ _ _ fun ⟨c, hc⟩ => free c (congrArg Prod.snd hc)
    · have found : ∃ c' ∈ s θ, (place c').1 = (place c).1 := ⟨c, hc, rfl⟩
      rw [show key θ (place c).1 = _ from dite_eq_left found, apart θ hθ found.choose_spec.1 hc found.choose_spec.2]
      simp [lists, inj.extend_apply]

/-- The positions of the non-zero entries. -/
def ones (x : κ → ZMod Q) : Finset κ := {c | x c ≠ 0}

/-- Without errors and with a binary secret, the right-hand side of a system is a sum of columns. -/
theorem planted_of_system {ρ : Law ((κ → ZMod Q) × (ι → ZMod Q))} (h : system ρ ≋[S, ε] unif _)
    (binary : ∀ p ∈ ρ.support, p.2 = 0 ∧ ∀ c, p.1 c ≠ 0 → p.1 c = 1) :
    planted ρ (fun p (A : κ → ι → ZMod Q) => ∑ c ∈ ones p.1, A c) ≋[S, ε] unif _ := by
  have h : planted ρ (fun p (A : Matrix ι κ (ZMod Q)) => A *ᵥ p.1 + p.2) ≋[S, ε] unif _ := h
  refine h.planted_map (fun A c i => A i c) id (fun A => ⟨fun i c => A c i, rfl⟩) surjective_id fun p hp A => ?_
  ext i
  rw [(binary p hp).1, add_zero, Finset.sum_apply, ones, sum_filter]
  show _ = ∑ c, A i c * p.1 c
  refine sum_congr rfl fun c _ => ?_
  split_ifs with hc
  exacts [by rw [(binary p hp).2 c hc, mul_one], by rw [not_not.1 hc, mul_zero]]

/-- With half as many rows, a sum of columns stays pseudorandom when its solution is conditioned on a likely event. -/
theorem AffIndist.columns_cond {ρ : Law Θ} {s : Θ → Finset κ}
    (h : planted ρ (fun θ (A : κ → ι' → G) => ∑ c ∈ s θ, A c) ≋[2 * S + 1, ε] unif _)
    (twice : 2 * Fintype.card ι ≤ Fintype.card ι') {E : Θ → Prop} (likely : 1 / 2 ≤ ρ.pr E) (hδ : 0 ≤ δ)
    (hε : 6 * ε ≤ δ ^ 2) : planted (ρ.cond E) (fun θ (A : κ → ι → G) => ∑ c ∈ s θ, A c) ≋[S, δ] unif _ := by
  obtain ⟨row, hrow⟩ : Nonempty (ι ⊕ ι ↪ ι') := Embedding.nonempty_of_card_le (by rw [Fintype.card_sum]; omega)
  let halves (v : ι' → G) := (fun i => v (row (.inl i)), fun i => v (row (.inr i)))
  have two : planted ρ (fun θ => Prod.map (fun A : κ → ι → G => ∑ c ∈ s θ, A c) fun A : κ → ι → G => ∑ c ∈ s θ, A c)
      ≋[2 * S + 1, ε] unif _ :=
    h.planted_map (fun A => (fun c => (halves (A c)).1, fun c => (halves (A c)).2)) halves
      (fun A => ⟨fun c => Function.extend row (Sum.elim (A.1 c) (A.2 c)) 0, by simp [halves, hrow.extend_apply]⟩)
      (fun v => ⟨Function.extend row (Sum.elim v.1 v.2) 0, by simp [halves, hrow.extend_apply]⟩)
      fun θ _ A => by ext <;> simp [halves]
  exact AffIndist.planted_cond (rhs := fun θ (A : κ → ι → G) => ∑ c ∈ s θ, A c) two likely hδ hε

/-- A hard system gives a hard subset sum with half as many rows if it has no error and a binary secret whose ones, half
the time, lie in different lists. -/
theorem subsetSum_of_system {ρ : Law ((κ → ZMod Q) × (ι' → ZMod Q))} (h : system ρ ≋[2 * S + 1, ε] unif _)
    (twice : 2 * Fintype.card ι ≤ Fintype.card ι') {place : κ → Λ × V} (inj : Injective place)
    (free : ∀ c, (place c).2 ≠ 0) (binary : ∀ p ∈ ρ.support, p.2 = 0 ∧ ∀ c, p.1 c ≠ 0 → p.1 c = 1)
    (apart : 1 / 2 ≤ ρ.pr fun p => Set.InjOn (fun c => (place c).1) (ones p.1))
    (hδ : 0 ≤ δ) (hε : 6 * ε ≤ δ ^ 2) : subsetSum (ι → ZMod Q) Λ V ≋[S, δ] unif _ :=
  subsetSum_of_separated ((planted_of_system h binary).columns_cond twice apart hδ hε) inj free
    fun p hp => ((Law.mem_support_cond (by linarith)).1 hp).2

/-- A vector of finite weight is binary, and the weight counts its ones. -/
theorem binary_of_weight_le {x : κ → ZMod Q} {γ : ℕ} (h : weight x ≤ γ) :
    (∀ c, x c ≠ 0 → x c = 1) ∧ #(ones x) ≤ γ := by
  refine ⟨fun c h0 => by_contra fun h1 => ?_, Nat.cast_le (α := ℕ∞).1 (le_trans ?_ h)⟩
  · simpa [h0, h1] using (single_le_sum (fun _ _ => bot_le) (mem_univ c)).trans h
  · rw [ones, card_filter, Nat.cast_sum]
    exact sum_le_sum fun c _ => by by_cases h0 : x c = 0 <;> simp only [ne_eq, h0] <;> split_ifs <;> simp_all

/-- With `2 γ²` lists, a random assignment of the columns separates `γ` of them at least half the time. -/
theorem pr_injOn [Nonempty Λ] {s : Finset κ} (h : 2 * #s ^ 2 ≤ Fintype.card Λ) :
    1 / 2 ≤ (unif (κ → Λ)).pr fun list => Set.InjOn list s := by
  have := pr_not_injective (ι := s) (α := Λ)
  rw [Law.pr_not, ← pr_unif_comp (law_restrict (Subtype.val_injective (p := (· ∈ s)))), Fintype.card_coe] at this
  have few : (#s ^ 2 / Fintype.card Λ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) two_pos]
    norm_cast
    omega
  refine le_trans ?_ (Law.pr_mono _ (E := fun list : κ → Λ => Injective fun c : s => list c)
    fun _ => Set.injOn_iff_injective.2)
  linarith

/-- **A hard system of weight `γ` without errors makes subset sum hard**, with `2 γ²` lists that are longer than its
secret. -/
theorem HasHardSystem.subsetSum [Nonempty Λ] {L γ T : ℕ} (h : HasHardSystem Q ι' T ε L 0 γ) (hT : 2 * S + 1 ≤ T)
    (twice : 2 * Fintype.card ι ≤ Fintype.card ι') (many : 2 * γ ^ 2 ≤ Fintype.card Λ) (long : L < Fintype.card V)
    (hδ : 0 ≤ δ) (hε : 6 * ε ≤ δ ^ 2) : subsetSum (ι → ZMod Q) Λ V ≋[S, δ] unif _ := by
  classical
  obtain ⟨κ, _, ρ, length, hard, noise, sparse⟩ := h
  obtain ⟨position⟩ : Nonempty (κ ↪ {v : V // ¬v = 0}) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
  obtain ⟨list, best⟩ := (unif (κ → Λ)).exists_ex_le fun list =>
    ρ.pr fun p => Set.InjOn list (ones p.1)
  refine subsetSum_of_system (hard.mono hT le_rfl) twice (place := fun c => (list c, (position c).1))
    (fun a b e => position.injective (Subtype.ext (congrArg Prod.snd e))) (fun c => (position c).2)
    (fun p hp => ⟨funext fun i => ?_, (binary_of_weight_le (sparse p hp)).1⟩) (le_trans ?_ best) hδ hε
  · have never : (ρ.pr fun p => p.2 i ≠ 0) = 0 :=
      le_antisymm (((noise i).rare le_rfl).trans (by simp)) (ρ.pr_nonneg _)
    exact not_not.1 (Law.pr_eq_zero_iff.1 never p hp)
  · refine le_trans (ρ.const_le_ex_support fun p hp => pr_injOn (Λ := Λ) (s := ones p.1)
      (le_trans ?_ many)) (Law.ex_comm _ _ _).le
    gcongr
    exact (binary_of_weight_le (sparse p hp)).2

end LpnToLwe
