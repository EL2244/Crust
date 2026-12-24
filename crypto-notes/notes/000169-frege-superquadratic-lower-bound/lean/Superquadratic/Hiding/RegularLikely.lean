import Shared.Probability.Concentration.CountingEvents
import Superquadratic.Hiding.Buckets
/-!
# The tables and seeds are almost surely regular (Lemma 9.5)

Each way of failing to be regular is a union of O(N²) events of probability at most N⁻³.
-/
namespace Superquadratic

/-- If at most one success is expected in n independent trials, then more than k occur with probability at most
1/(k + 1)! ≤ 2⁻ᵏ. -/
private theorem pr_many_successes {α : Type} (ν : Law α) (E : α → Prop) [DecidablePred E] {n : ℕ}
    (rare : n * ν.pr E ≤ 1) (k : ℕ) :
    ((ν.iid (Fin n)).pr fun x => k < (Finset.univ.filter fun i => E (x i)).card) ≤ 1 / 2 ^ k := by
  have := ν.pr_nonneg E
  have factorial : (2 : ℝ) ^ k ≤ (k + 1).factorial := by
    exact_mod_cast (by simpa [add_comm] using Nat.factorial_mul_pow_le_factorial (m := 1) (n := k))
  calc _ ≤ _ := Law.pr_le_card_le_pow_div_factorial (fun _ : Fin n => ν) .univ (fun _ => E) (k + 1)
    _ = (n * ν.pr E) ^ (k + 1) / (k + 1).factorial := by simp
    _ ≤ 1 / 2 ^ k := div_le_div₀ zero_le_one (pow_le_one₀ (by positivity) rare) (by positivity) factorial

section
variable [Parameters] {α ι : Type}

/-- The event has probability at most n/N³. -/
private def Unlikely (ν : Law α) (n : ℕ) (E : α → Prop) : Prop := ν.pr E ≤ n / (N : ℝ) ^ 3

private theorem Unlikely.union [Fintype ι] {ν : Law α} {n : ℕ} {E : ι → α → Prop} (h : ∀ i, Unlikely ν n (E i)) :
    Unlikely ν (Fintype.card ι * n) fun a => ∃ i, E i a :=
  (Law.pr_exists_le_card_mul_const _ h).trans_eq (by rw [Nat.cast_mul, mul_div_assoc])

private theorem Unlikely.or {ν : Law α} {n n' : ℕ} {E E' : α → Prop} (h : Unlikely ν n E) (h' : Unlikely ν n' E') :
    Unlikely ν (n + n') fun a => E a ∨ E' a :=
  ((ν.pr_or_le E E').trans (add_le_add h h')).trans_eq (by rw [Nat.cast_add, add_div])

/-- A surjective additive function of the tables and seeds is a uniform word. -/
private theorem unlikely_word (f : World → Word) (y : Word) (additive : ∀ W W', f (W + W') = f W + f W')
    (onto : Function.Surjective f) : Unlikely (unif World) 1 fun W => f W = y := by
  refine (pr_eq_of_unif (law_of_surjective (AddMonoidHom.mk' f additive) onto) y).trans_le ?_
  rw [card_word, Nat.cast_pow, Nat.cast_one]

private theorem unlikely_zero_sum (j : Fin 7 → Index) : Unlikely (unif World) 1 fun W => ∑ t, W.tables t (j t) = 0 :=
  unlikely_word _ _ (fun _ _ => Finset.sum_add_distrib) fun y =>
    ⟨(fun t _ => if t = 0 then y else 0, 0), by simp [World.tables]⟩

private theorem unlikely_overflow (B : Bucket) :
    Unlikely (unif World) 1 fun W => 21 * μ < (received W.background B).card := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 N_pos
  rw [Unlikely, pr_unif_prod]
  refine Law.ex_le_const _ fun T => ?_
  have hits := pr_decoy_sendsTo T B
  unfold SendsTo at hits
  calc _ = ((unif Seed).iid (Fin (N - 1))).pr fun seeds => 21 * μ < (received (background T seeds) B).card := by
        rw [← unif_fun]; exact pr_unif_fst fun seeds => 21 * μ < (received (background T seeds) B).card
    _ ≤ ((unif Seed).iid (Fin (N - 1))).pr fun seeds =>
        21 * μ < (Finset.univ.filter fun i => address B.stage (tile (decoy T (seeds i)) B.site) = B.address).card :=
      Law.pr_mono _ fun seeds many => many.trans_le (by
        rw [received, background, Finset.image_image, Finset.filter_image]; exact Finset.card_image_le)
    _ ≤ 1 / 2 ^ (21 * μ) := pr_many_successes _ (fun d => address B.stage (tile (decoy T d) B.site) = B.address) (by
        rw [hits, mul_one_div, div_le_one N_pos]; exact Nat.cast_le.2 (Nat.sub_le _ _)) _
    _ = _ := by rw [N_eq_two_pow]; push_cast; ring

private theorem unlikely_same_decoy (x : Site) (i i' : Fin (N - 1)) :
    Unlikely (unif World) 1 fun W => i ≠ i' ∧ (W.decoySeeds i).1 x = (W.decoySeeds i').1 x := by
  by_cases same : i' = i
  · rw [Unlikely, Law.pr_eq_zero _ fun _ h => h.1 same.symm]; positivity
  refine (Law.pr_mono _ fun W h => sub_eq_zero.2 h.2).trans
    (unlikely_word (fun W => (W.decoySeeds i).1 x - (W.decoySeeds i').1 x) 0 (fun _ _ => add_sub_add_comm ..) fun y => ?_)
  exact ⟨(0, fun k => (fun _ => if k = i then y else 0, 0), 0), by simp [World.decoySeeds, same]⟩

private theorem unlikely_same_version (x : Site) (i : Fin (N - 1)) (z : Zone) (j : Index) :
    Unlikely (unif World) 1 fun W => (W.decoySeeds i).1 x = W.version ⟨z, j, 0⟩ x .id := by
  refine (Law.pr_mono _ fun W h => sub_eq_iff_eq_add'.2 h).trans
    (unlikely_word (fun W => (W.decoySeeds i).1 x - plantedIds W.plantedSeed x) (if x = topMiddle z then padded j else 0)
      (fun W W' => ?_) fun y => ⟨(0, fun _ => (fun _ => y, 0), 0), ?_⟩)
  · rw [← add_sub_add_comm]
    refine congrArg (_ - ·) ?_
    unfold plantedIds
    split
    exacts [rfl, (add_zero _).symm]
  · simp [World.decoySeeds, World.plantedSeed, plantedIds]

/-- **Lemma 9.5.** The tables and seeds are regular with probability 1 − O(1/N). -/
theorem pr_not_regular_le : ((unif World).pr fun W => ¬W.Regular) ≤ (29 * area + 1 : ℕ) / (N : ℝ) := by
  have unlikely := (Unlikely.union unlikely_zero_sum).or <| Unlikely.union fun x : Site =>
    (Unlikely.union fun ℓ : Fin (14 * μ + 1) => Unlikely.union fun a => unlikely_overflow ⟨x, ℓ, a⟩).or <|
    Unlikely.union fun i => (Unlikely.union (unlikely_same_decoy x i)).or
      (Unlikely.union fun z => Unlikely.union (unlikely_same_version x i z))
  refine ((Law.pr_mono _ fun W irregular => ?_).trans unlikely).trans ?_
  · by_contra none
    refine irregular ⟨fun j h => none (.inl ⟨j, h⟩), fun B => Nat.le_of_not_lt fun h => ?_,
      fun x i i' h => by_contra fun ne => none (.inr ⟨x, .inr ⟨i, .inl ⟨i', ne, h⟩⟩⟩),
      fun x i ζ h => none (.inr ⟨x, .inr ⟨i, .inr ⟨ζ.zone, ζ.index, h⟩⟩⟩)⟩
    -- A bucket beyond stage 14μ receives what the one at that stage does.
    refine none (.inr ⟨B.site, .inl ⟨⟨min B.stage (14 * μ), by omega⟩, B.address, h.trans_le ?_⟩⟩)
    refine Finset.card_le_card fun θ hθ => ?_
    obtain ⟨source, sends⟩ := Finset.mem_filter.1 hθ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 source
    exact (sendsTo_min_stage.2 sends).mem_received hl
  · have m_le : m ≤ N := Nat.le_self_pow (by omega) m
    have μ_lt : μ < m := Nat.lt_two_pow_self
    have count : N + area * ((14 * μ + 1) * N + (N - 1) * (N - 1 + 14 * m)) ≤ (29 * area + 1) * N ^ 2 :=
      calc _ ≤ N * N + area * (14 * N * N + N * (N + 14 * N)) := by
            gcongr <;> first | exact Nat.le_mul_self N | omega
        _ = _ := by ring
    have tuples : Fintype.card (Fin 7 → Index) = N := by rw [Fintype.card_fun, card_index, Fintype.card_fin, N]
    have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 N_pos
    simp only [tuples, card_site, card_address, card_index, Fintype.card_fin, mul_one]
    calc _ ≤ (((29 * area + 1) * N ^ 2 : ℕ) : ℝ) / (N : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (Nat.cast_le.2 count) (by positivity)
      _ = _ := by push_cast; field_simp

end

/-- The tables and seeds are almost surely regular. -/
theorem regular_likely {ε : ℝ} (hε : 0 < ε) : for_large_b ((unif World).pr fun W => ¬W.Regular) ≤ ε := by
  filter_upwards [constant_le_r fun _ => ⌈((29 * area + 1 : ℕ) : ℝ) / ε⌉₊, large_κ] with _ big hκ
  have r_le : r ≤ N := r_le_u.trans (N_eq ▸ Nat.le_self_pow (by omega) u)
  refine pr_not_regular_le.trans ?_
  rw [div_le_iff₀' (Nat.cast_pos.2 N_pos), ← div_le_iff₀ hε]
  exact Nat.ceil_le.1 (big.trans r_le)

end Superquadratic
