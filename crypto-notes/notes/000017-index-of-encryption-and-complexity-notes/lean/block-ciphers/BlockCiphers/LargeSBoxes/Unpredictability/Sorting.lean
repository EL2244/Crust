import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByTags

/-! Sorting random equations by the word at which they look up the S-box. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke KeySearch Classical
open SampleTests (so_pair so_restrict)
open AnyPredicate (Hid so_move so_G so_circ so_bad so_good)

/-- Sorting samples by a tag, for labels of any type and keys of any distribution. -/
theorem cs_sort {Tg Z Y Ω K : Type} {G : ℕ} [Fintype Tg] [Nonempty Tg] [Bits Tg] [Faithful Tg] [Finite Z] [Nonempty Z] [Bits Z] [Bits Y] [Nonempty Y]
    [Finite Ω] [Nonempty Ω] [Bits K] (κ : Ω → K) (ℓ : Ω → Tg → Z → Y) {n B τ s : ℕ} {δ : ℝ} (hn : Fintype.card Tg = n)
    (h : Hid (fun ω : Ω × (Fin G × Fin (n * B) → Tg × Z) => (ω.2, fun c : Fin G × Fin (n * B) => ℓ ω.1 (ω.2 c).1 (ω.2 c).2)) (fun ω => κ ω.1) τ
      (s + n * G * (n * B * (2 * len Tg + 3 * (len (Z × Y) + 1)))) δ) :
    Hid (fun ω : Ω × (Tg × Fin G → Z) => (ω.2, fun r : Tg × Fin G => ℓ ω.1 r.1 (ω.2 r))) (fun ω => κ ω.1) τ s
      (δ + (n * G : ℕ) * (1 / 2) ^ B) := fun L _ A hL hC => by
  obtain ⟨z₀⟩ : Nonempty (Z × Y) := inferInstance
  have c := so_circ (Tg := Tg) (G := G) (N := n * B) z₀
  rw [hn] at c
  have p1 : IsProj fun x : (Fin G × Fin (n * B) → Tg × Z) × (Fin G × Fin (n * B) → Y) =>
      ((fun c => ((x.1 c).1, (x.1 c).2, x.2 c), fun _ => 0) : (Fin G × Fin (n * B) → Tg × Z × Y) × (Fin G × Fin (n * B) → F2)) :=
    IsProj.prodMk (by fun_prop) (IsProj.const _)
  have p2 : IsProj fun x : (Tg × Fin G → Z × Y) × (Tg × Fin G → F2) =>
      ((fun r => (x.1 r).1, fun r => (x.1 r).2) : (Tg × Fin G → Z) × (Tg × Fin G → Y)) := by fun_prop
  have w := h L _ hL ((hC.comp_proj p2).comp (c.comp_proj p1))
  let E : (Fin G × Fin (n * B) → Tg) × Ω × (Fin G × Fin (n * B) → Z) ≃ Ω × (Fin G × Fin (n * B) → Tg × Z) :=
    ⟨fun p => (p.2.1, fun c => (p.1 c, p.2.2 c)), fun w => (fun c => (w.2 c).1, w.1, fun c => (w.2 c).2), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law, pr_unif_prod] at w
  refine le_trans ?_ (add_le_add w (so_bad (G := G) (B := B) hn))
  rw [Law.pr_eq _ fun Λ : Fin G × Fin (n * B) → Tg => ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1, ← Law.ex_add]
  refine Law.const_le_ex _ fun Λ => ?_
  by_cases g : ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1
  · rw [ite_eq_left g]
    exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
  · rw [ite_eq_right g, add_zero]
    obtain ⟨S, inj, h0, hS⟩ := so_good z₀ Λ g
    have un := so_pair (law_id (Ω := Ω)) (so_restrict (Ω := Z) inj)
    rw [← un, pr_law]
    refine Law.pr_mono _ fun ω ⟨l, hl⟩ => ⟨l, ?_⟩
    have e := hS (fun c => (ω.2 c, ℓ ω.1 (Λ c) (ω.2 c))) fun _ => 0
    show A (fun r => ((so_G z₀ (fun c => (Λ c, ω.2 c, ℓ ω.1 (Λ c) (ω.2 c)), fun _ => 0)).1 r).1,
      fun r => ((so_G z₀ (fun c => (Λ c, ω.2 c, ℓ ω.1 (Λ c) (ω.2 c)), fun _ => 0)).1 r).2) l = κ ω.1
    rw [e]
    simp only [h0]
    exact hl

theorem sortEquationsStep : SortEquationsStep := ⟨4, fun u Ω A _ _ _ _ _ κ Q G B M s τ hu hA hτ hM hB H => by
  have lt : τ < 2 ^ τ := Nat.lt_two_pow_self
  have cd : Fintype.card (V u) = 2 ^ u := by simp
  have n1 : len (V u) = u := by simp
  have sz : 2 ^ u * G * (2 ^ u * B * (2 * len (V u) + 3 * (len (A × V u) + 1))) ≤ 2 ^ (3 * τ + 4) := by
    have a2 : 2 * len (V u) + 3 * (len (A × V u) + 1) ≤ 2 ^ τ * 16 := by rw [len_prod, n1]; omega
    calc _ = 2 ^ u * (G * (2 ^ u * B)) * (2 * len (V u) + 3 * (len (A × V u) + 1)) := by ring
      _ ≤ 2 ^ τ * 2 ^ τ * (2 ^ τ * 16) := Nat.mul_le_mul (Nat.mul_le_mul (pbp hu) (hM.trans hτ)) a2
      _ = _ := by ring
  have sz' := pbu (4 * τ + 4) sz
  obtain ⟨e⟩ : Nonempty (Fin G × Fin (2 ^ u * B) ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; exact hM)
  have p3 : IsProj fun w : (Fin M → V u × A) × (Fin M → V u) =>
      ((fun c => w.1 (e c), fun c => w.2 (e c)) : (Fin G × Fin (2 ^ u * B) → V u × A) × (Fin G × Fin (2 ^ u * B) → V u)) := by fun_prop
  have h2 := so_move (v' := fun ω : Ω × (Fin G × Fin (2 ^ u * B) → V u × A) =>
      (ω.2, fun c : Fin G × Fin (2 ^ u * B) => κ ω.1 (ω.2 c).1 + Q (κ ω.1, (ω.2 c).2)))
    (κ' := fun ω => κ ω.1) H _ _ (fun x => x) (so_pair (law_id (Ω := Ω)) (so_restrict (Ω := V u × A) e.injective)) p3 IsProj.id
    (fun ω => rfl) fun ω => rfl
  have h3 := cs_sort (s := s) κ (fun (ω : Ω) (v : V u) (a : A) => κ ω v + Q (κ ω, a)) cd
    fun L _ C hL hC => h2 L C hL (hC.mono (Nat.add_le_add_left sz' s))
  have sm : ((2 ^ u * G : ℕ) : ℝ) * (1 / 2) ^ B ≤ 1 / 8 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 2 ^ u * G * 8 ≤ 1 * 2 ^ B by omega)
  exact fun L _ C hL hC => (h3 L C hL hC).trans (by linarith)⟩

end BlockCiphers.LargeSBoxes
