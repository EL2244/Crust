import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByTags

/-! # Sorting noisy samples

Noisy samples are sorted by the position of the key bit that is added to the predicate. If the key is hard to list from
enough samples at uniform positions, then it is hard to list from a fixed number of samples for each such position
(`sortSt`).

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke KeySearch Classical
open SampleTests (so_pair so_restrict)
open AnyPredicate (Hid list_unpredictable_transfer sortedSamples hasCirc_sortedSamples pr_tag_missing_le
  sortedSamples_of_no_tag_missing)

/-- If the key is hard to list from G batches of nB samples with uniform tags, then it is hard to list from G samples
for each of the n tags. The reduction picks a sample with each tag from each batch, and some pick fails with probability
at most nG 2^-B. Each sample has a secret coin in C, for its noise. -/
theorem hard_to_list_sorted_by_tag {Tg Z K C : Type} {G : ℕ} [Fintype Tg] [Nonempty Tg] [Bits Tg] [Faithful Tg]
    [Finite Z] [Nonempty Z] [Bits Z] [Finite K] [Nonempty K] [Bits K] [Finite C] [Nonempty C] (ℓ : K → Tg → Z → C → F2)
    {n B τ s : ℕ} {δ : ℝ} (hn : Fintype.card Tg = n)
    (h : Hid (fun ω : (Fin G × Fin (n * B) → Tg × Z) × K × (Fin G × Fin (n * B) → C) =>
      (ω.1, fun c : Fin G × Fin (n * B) => ℓ ω.2.1 (ω.1 c).1 (ω.1 c).2 (ω.2.2 c))) (fun ω => ω.2.1) τ
      (s + n * G * (n * B * (2 * len Tg + 3 * (len Z + 1)))) δ) :
    Hid (fun ω : (Tg × Fin G → Z) × K × (Tg × Fin G → C) => (ω.1, fun r : Tg × Fin G => ℓ ω.2.1 r.1 (ω.1 r) (ω.2.2 r)))
      (fun ω => ω.2.1) τ s (δ + (n * G : ℕ) * (1 / 2) ^ B) := fun L _ A hL hC => by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  -- The reduction sorts its samples and runs A.
  have c := hasCirc_sortedSamples (Tg := Tg) (G := G) (N := n * B) z₀
  rw [hn] at c
  have w := h L (fun x => A (sortedSamples z₀ x)) hL (hC.comp c)
  -- Fix the tags Λ of all the samples.
  let E : (Fin G × Fin (n * B) → Tg) × (Fin G × Fin (n * B) → Z) × K × (Fin G × Fin (n * B) → C) ≃
      (Fin G × Fin (n * B) → Tg × Z) × K × (Fin G × Fin (n * B) → C) :=
    ⟨fun p => (fun c => (p.1 c, p.2.1 c), p.2.2), fun w => (fun c => (w.1 c).1, fun c => (w.1 c).2, w.2), fun _ => rfl,
      fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law, pr_unif_prod] at w
  refine le_trans ?_ (add_le_add w (pr_tag_missing_le (G := G) (B := B) hn))
  rw [Law.pr_eq _ fun Λ : Fin G × Fin (n * B) → Tg => ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1, ← Law.ex_add]
  refine Law.const_le_ex _ fun Λ => ?_
  by_cases g : ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1
  -- The case in which some batch lacks some tag is paid for by the second term of the bound.
  · rw [ite_eq_left g]
    exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
  -- Otherwise the samples picked are distinct, and so distributed just as A expects.
  · rw [ite_eq_right g, add_zero]
    obtain ⟨S, inj, h0, hS⟩ := sortedSamples_of_no_tag_missing z₀ Λ g
    have un := so_pair (so_restrict (Ω := Z) inj) (so_pair (law_id (Ω := K)) (so_restrict (Ω := C) inj))
    rw [← un, pr_law]
    refine Law.pr_mono _ fun ω ⟨l, hl⟩ => ⟨l, ?_⟩
    show A (sortedSamples z₀ (fun c => (Λ c, ω.1 c), fun c => ℓ ω.2.1 (Λ c) (ω.1 c) (ω.2.2 c))) l = ω.2.1
    rw [hS]
    simp only [h0]
    exact hl

/-- Use the first position of each sample as its tag. -/
theorem sortSt : SortedSamplesHideKey := ⟨4, fun k Q a b u G B M s τ hu hk hτ hM hB H => by
  -- The sorting circuit has at most 2^(4τ + 4) gates.
  have lt : τ < 2 ^ τ := Nat.lt_two_pow_self
  have cd : Fintype.card (V u) = 2 ^ u := by simp
  have n1 : len (V u) = 1 * u := by simp
  have n2 : len (Fin k → V u) = k * u := by simp
  have lT : len (V u) ≤ 2 ^ τ * 2 ^ τ := n1 ▸ Nat.mul_le_mul (by omega) (by omega)
  have lZ : len (Fin k → V u) ≤ 2 ^ τ * 2 ^ τ := n2 ▸ Nat.mul_le_mul (by omega) (by omega)
  have sz : 2 ^ u * G * (2 ^ u * B * (2 * len (V u) + 3 * (len (Fin k → V u) + 1))) ≤ 2 ^ (4 * τ + 4) := by
    have sq : 0 < 2 ^ τ * 2 ^ τ := Nat.mul_pos (Nat.two_pow_pos τ) (Nat.two_pow_pos τ)
    have a2 : 2 * len (V u) + 3 * (len (Fin k → V u) + 1) ≤ 2 ^ τ * 2 ^ τ * 16 := by omega
    calc _ = 2 ^ u * (G * (2 ^ u * B)) * (2 * len (V u) + 3 * (len (Fin k → V u) + 1)) := by ring
      _ ≤ 2 ^ τ * 2 ^ τ * (2 ^ τ * 2 ^ τ * 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hu) (hM.trans hτ)) a2
      _ = _ := by ring
  -- Take G batches from the M samples, and split each hyperedge into its first position and the rest.
  let E : (Fin (k + 1) → V u) ≃ V u × (Fin k → V u) :=
    ⟨fun z => (z 0, fun j => z j.succ), fun p => Fin.cons p.1 p.2,
      fun z => funext fun i => Fin.cases rfl (fun _ => rfl) i, fun _ => rfl⟩
  have p1 : IsProj fun z : Fin (k + 1) → V u => ((z 0, fun j => z j.succ) : V u × (Fin k → V u)) := by fun_prop
  obtain ⟨e⟩ : Nonempty (Fin G × Fin (2 ^ u * B) ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; exact hM)
  have l3 : (law fun (z : Fin M → Fin (k + 1) → V u) (c : Fin G × Fin (2 ^ u * B)) => E (z (e c))) = unif _ :=
    (law_comp (so_restrict (Ω := Fin (k + 1) → V u) e.injective)
       fun (y : Fin G × Fin (2 ^ u * B) → Fin (k + 1) → V u) c => E (y c)).trans
      (law_pi_unif fun _ => law_bijective E.bijective)
  have p3 : IsProj fun w : (Fin M → Fin (k + 1) → V u) × (Fin M → F2) =>
      ((fun c => E (w.1 (e c)), fun c => w.2 (e c)) :
        (Fin G × Fin (2 ^ u * B) → V u × (Fin k → V u)) × (Fin G × Fin (2 ^ u * B) → F2)) :=
    IsProj.prodMk (IsProj.pi (δ := fun _ : Fin G × Fin (2 ^ u * B) => V u × (Fin k → V u)) fun c =>
      p1.comp (f := fun w : (Fin M → Fin (k + 1) → V u) × (Fin M → F2) => w.1 (e c)) (by fun_prop)) (by fun_prop)
  -- The key is hard to list from these batches.
  have h2 := list_unpredictable_transfer
    (v' := fun ω : (Fin G × Fin (2 ^ u * B) → V u × (Fin k → V u)) × (V u → F2) ×
        (Fin G × Fin (2 ^ u * B) → Fin (b + 1)) =>
      (ω.1, fun c : Fin G × Fin (2 ^ u * B) => (Q fun j => ω.2.1 ((ω.1 c).2 j)) + nz a (ω.2.2 c) + ω.2.1 (ω.1 c).1))
    (κ' := fun ω => ω.2.1) H _ _ (fun x => x)
    (so_pair l3 (so_pair (law_id (Ω := V u → F2)) (so_restrict (Ω := Fin (b + 1)) e.injective))) p3 IsProj.id
    (fun ω => Prod.ext rfl (funext fun c => add_right_comm _ _ _)) fun ω => rfl
  -- Sort them. Some tag is missing with probability at most 1/8.
  have h3 := hard_to_list_sorted_by_tag (s := s)
    (fun (x : V u → F2) (v : V u) (z : Fin k → V u) (c : Fin (b + 1)) => (Q fun j => x (z j)) + nz a c + x v) cd
    fun L _ A hL hA => h2 L A hL (hA.mono (Nat.add_le_add_left sz s))
  have sm : ((2 ^ u * G : ℕ) : ℝ) * (1 / 2) ^ B ≤ 1 / 8 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 2 ^ u * G * 8 ≤ 1 * 2 ^ B by omega)
  exact fun L _ A hL hA => (h3 L A hL hA).trans (by linarith)⟩

end NoisyParity
