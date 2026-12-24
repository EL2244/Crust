import NearLinearGoldreich.Conditions
import NearLinearGoldreich.Parities.Predictor
import NearLinearGoldreich.Parities.Votes

/-! # Pointers in groups (Step 1 of Lemma 7.1)

The problem Par gives every pointer its own secret. It is at least as hard as a sum of ν parities of k bits, in which
each group of k pointers shares one key: add further pointers and uniform secrets, and fix them. -/
open scoped Classical

set_option synthInstance.maxSize 2048
noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)

variable {v k ν K m τ : ℕ}

/-- The sum of ν parities under separate keys. -/
def total (x : Fin ν → Secret v) (a : Fin ν → Tuple v k) : F2 := ∑ i, xorAt (x i) (a i)

/-- The sum of one bit from each of K secrets. -/
def readAll (σ : Secrets v K) (t : Fin K → V v) : F2 := ∑ q, σ q (t q)

/-- The entries of t, with those of a in the places e. -/
def embed {β : Type} (e : Fin ν × Fin k ↪ Fin K) (t : Fin K → β) (a : Fin ν → Fin k → β) : Fin K → β :=
  extend e (fun p => a p.1 p.2) t

variable {β : Type} (e : Fin ν × Fin k ↪ Fin K)

theorem embed_add [Add β] (t t' : Fin K → β) (a a' : Fin ν → Fin k → β) : embed e (t + t') (a + a') = embed e t a + embed e t' a' := by
  funext q
  by_cases h : ∃ p, e p = q
  · obtain ⟨p, rfl⟩ := h
    simp only [embed, Pi.add_apply, e.injective.extend_apply]
  · simp only [embed, Pi.add_apply, extend_apply' _ _ _ h]

theorem embed_self (t : Fin K → β) : embed e t (fun i l => t (e (i, l))) = t := by
  funext q
  by_cases h : ∃ p, e p = q
  · obtain ⟨p, rfl⟩ := h
    exact e.injective.extend_apply ..
  · exact extend_apply' _ _ _ h

theorem readAll_embed (σ : Secrets v K) (x : Fin ν → Secret v) (t : Fin K → V v) (a : Fin ν → Tuple v k) :
    readAll (σ + embed e 0 fun i _ => x i) (embed e t a) = total x a + readAll σ (embed e t a) := by
  have outside (q) (_ : q ∈ univ) (hq : q ∉ univ.map e) : embed e (0 : Secrets v K) (fun i _ => x i) q (embed e t a q) = 0 :=
    congrFun (extend_apply' (f := e) (fun p => x p.1) (0 : Secrets v K) q fun ⟨p, h⟩ => hq (mem_map.2 ⟨p, mem_univ p, h⟩)) _
  simp only [readAll, Pi.add_apply, sum_add_distrib]
  rw [add_comm, ← sum_subset (subset_univ _) outside, sum_map]
  simp only [embed, e.injective.extend_apply, Fintype.sum_prod_type, total, xorAt]

/-- A predictor for K pointers gives one for ν groups. -/
theorem unpredictable_pointers {I : Type} [Fintype I] (e : Fin ν × Fin k ↪ Fin K) {μ : Law (I → F2)} {δ : ℝ}
    (few : Fintype.card I ≤ 2 ^ τ) (short : ν * (k * v) + 1 ≤ τ)
    (h : ∀ A, Small τ 20 A → |correlation (total (ν := ν) (k := k) (v := v)) μ A| ≤ δ) {A} (hA : Small τ 1 A) :
    |correlation (readAll (v := v) (K := K)) μ A| ≤ δ := by
  let Old := Secrets v K × (I → Fin K → V v) × (Fin K → V v)
  let New := (Fin ν → Secret v) × (I → Fin ν → Tuple v k) × (Fin ν → Tuple v k)
  have keys (σ σ' : Secrets v K) (x x' : Fin ν → Secret v) : (σ + σ' + embed e 0 fun i _ => (x + x') i) =
      (σ + embed e 0 fun i _ => x i) + (σ' + embed e 0 fun i _ => x' i) := by
    rw [add_add_add_comm, ← embed_add, add_zero]
    rfl
  let mix : Old × New →+ Old := AddMonoidHom.mk'
    (fun p => (p.1.1 + embed e 0 fun i _ => p.2.1 i, fun α => embed e (p.1.2.1 α) (p.2.2.1 α), embed e p.1.2.2 p.2.2.2)) fun p q =>
    Prod.ext (keys p.1.1 q.1.1 p.2.1 q.2.1) (Prod.ext (funext fun α => embed_add e (p.1.2.1 α) (q.1.2.1 α) (p.2.2.1 α) (q.2.2.1 α))
      (embed_add e p.1.2.2 q.1.2.2 p.2.2.2 q.2.2.2))
  have uniform : law mix = unif Old := law_of_surjective mix fun ω =>
    ⟨((ω.1 - embed e 0 fun _ _ => 0, ω.2), 0, fun α i l => ω.2.1 α (e (i, l)), fun i l => ω.2.2 (e (i, l))),
      Prod.ext (sub_add_cancel ..) (Prod.ext (funext fun α => embed_self e _) (embed_self e _))⟩
  unfold correlation
  rw [← Law.ex_comm, ← ex_of_law uniform, ex_unif_pair]
  refine abs_ex_le _ fun ⟨σ, W, t⟩ => ?_
  let A' (p : (I → Fin ν → Tuple v k) × (I → F2) × (Fin ν → Tuple v k)) : F2 :=
    A (fun α => embed e (W α) (p.1 α), fun α => p.2.1 α + readAll σ (embed e (W α) (p.1 α)), embed e t p.2.2) + readAll σ (embed e t p.2.2)
  have correct {α : Type} [Bits α] {c : ℕ} {g : α → F2 × (Fin ν → Tuple v k)} (hg : Small τ c g) (t : Fin K → V v) :=
    hg.table (fun q => q.1 + readAll σ (embed e t q.2)) (by simp; omega) (by simp; omega)
  have small : Small τ 20 A' :=
    (correct ((hA.comp ((Small.proj (f := fun (p : _ × (I → F2) × (Fin ν → Tuple v k)) α => embed e (W α) ((p.1 : I → _) α))
      (by unfold embed; fun_prop)).pair
      ((Small.pi few fun α => correct (Small.proj (f := fun p => (p.2.1 α, p.1 α)) (by fun_prop)) (W α)).pair
        (Small.proj (f := fun p => embed e t p.2.2) (by unfold embed; fun_prop))))).pair
      (Small.proj (f := fun p => p.2.2) (by fun_prop))) t).mono (by decide)
  refine le_of_eq_of_le (congrArg _ ?_) (h A' small)
  rw [Law.ex_comm]
  refine ex_congr μ fun n => ex_congr _ fun ω => congrArg sign ?_
  show A (fun α => embed e (W α) (ω.2.1 α), fun α => readAll (σ + embed e 0 fun i _ => ω.1 i) (embed e (W α) (ω.2.1 α)) + n α,
    embed e t ω.2.2) + readAll (σ + embed e 0 fun i _ => ω.1 i) (embed e t ω.2.2) = _
  simp only [A', readAll_embed, add_right_comm _ (readAll σ _), ← add_assoc]

/-- Par is hard if sums of ν parities with one noise bit are unpredictable. -/
theorem paritiesHard_of_unpredictable {b δ : ℝ} {S : ℕ} (δ0 : 0 ≤ δ) (pointers : ν * k ≤ K) (size : S + 2 ^ m ≤ 2 ^ τ)
    (short : ν * (k * v) + 1 ≤ τ) (h : ∀ (Coin : Type) [Finite Coin] [Nonempty Coin] (e : Coin → F2), bias e = b → ∀ A, Small τ 20 A →
      |correlation (total (ν := ν) (k := k) (v := v)) (noiseString (V m) e) A| ≤ δ) : ParitiesHard m v K b S (2 ^ m * δ) := by
  intro Coin _ _ noise rate
  obtain ⟨e⟩ : Nonempty (Fin ν × Fin k ↪ Fin K) := Embedding.nonempty_of_card_le (by simpa using pointers)
  have card : Fintype.card (V m) = 2 ^ m := by simp
  have main := pseudorandom_of_unpredictable (I := V m) (S := S) (readAll (v := v) (K := K)) noise δ0 fun A hA =>
    unpredictable_pointers e (by omega) short (h Coin noise (by rw [bias_eq, rate]; ring)) fun _ => hA.mono (by rw [pow_one]; omega)
  let coins : Wiring m v K × Secrets v K × (V m → Coin) ≃ (V m → Coin) × Secrets v K × (V m → Fin K → V v) :=
    ⟨fun ω => (ω.2.2, ω.2.1, fun α q => ω.1 q α), fun ω => (fun q α => ω.2.2 α q, ω.2.1, ω.1), fun _ => rfl, fun _ => rfl⟩
  have transposed := (main.comp_key (law_bijective coins.bijective)).map_proj
    (f := fun s => ((fun q α => s.1 α q, s.2) : Wiring m v K × (V m → F2))) (by fun_prop)
    (law_bijective (bijective_iff_has_inverse.2 ⟨fun s => (fun α q => s.1 q α, s.2), fun _ => rfl, fun _ => rfl⟩))
  exact transposed.mono le_rfl (le_of_eq (by rw [card]; push_cast; rfl))

end NearLinearGoldreich.Recovery
