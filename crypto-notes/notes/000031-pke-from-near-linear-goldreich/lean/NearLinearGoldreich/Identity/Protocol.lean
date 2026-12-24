import NearLinearGoldreich.Identity.Frames
import NearLinearGoldreich.Identity.Sharing

/-! # Many factors: five extensions are enough (Lemma 13.6, Steps 2 and 3)

The first extension of the frame shares every factor between Alice and Bob. The next three are the steps of the protocol,
and the last brings Alice's shares together. Bob holds short sums of cylinder intersections. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm Frame

variable {A K : Type} {L : Layout} {F F' : Frame A L} {k ρ Λ a i B : ℕ} {g h : A × L.Row → F2}

/-- Alice holds sums of products with one factor from each of the four spaces after the first k. -/
def Alice (F : Frame A L) (k ρ : ℕ) : Filtration (A × L.Row) :=
  .ofProducts (fun a g => ∃ φ : Fin 4 → A × L.Row → F2, (∀ j : Fin 4, φ j ∈ F.space (k + j) (a * ρ)) ∧ g = ∏ j, φ j)
    ⟨fun _ => 1, fun _ => one_mem_space, prod_const_one.symm⟩
    (fun ⟨φ, hφ, eq⟩ le => ⟨φ, fun j => space_mono (hφ j) (Nat.mul_le_mul_right _ le), eq⟩)
    (fun ⟨φ, hφ, eq⟩ ⟨ψ, hψ, eq'⟩ => ⟨fun j => φ j * ψ j, fun j => by rw [add_mul]; exact mul_mem_space (hφ j) (hψ j),
      by rw [eq, eq', prod_mul_distrib]⟩)

theorem alice_iff : (Alice F k ρ).At a g ↔
    SumOf (fun g => ∃ φ : Fin 4 → A × L.Row → F2, (∀ j : Fin 4, φ j ∈ F.space (k + j) (a * ρ)) ∧ g = ∏ j, φ j) (2 ^ a) g := .rfl

theorem alice_of_space (hg : g ∈ F.space i (a * ρ)) (le : k ≤ i) (lt : i < k + 4) : (Alice F k ρ).At a g := by
  refine alice_iff.2 (.mono (.single ⟨fun j => if j = ⟨i - k, by omega⟩ then g else 1, fun j => ?_, by simp⟩) (Nat.two_pow_pos a))
  show (if _ then _ else _) ∈ _
  split
  · next e => rwa [e, Nat.add_sub_cancel' le]
  · exact one_mem_space

/-- A function of Alice times one more factor lies in the new space, up to cylinder intersections. -/
theorem Frame.Extends.times (next : F'.Extends F ρ Λ) (hg : (Alice F k ρ).At a g) (hh : h ∈ F.space i ρ) :
    ∃ v ∈ F'.space F.k ((5 * a + 6) * ρ), ∃ c, (Cyl withoutShort).At (Λ + a) c ∧ g * h = v + c := by
  obtain ⟨J, _, term, few, hterm, rfl⟩ := hg
  choose φ hφ eq using hterm
  choose v hv c hc product using fun n => next.products (Fin.cases i fun j : Fin 4 => k + j) (a * ρ + ρ) (Fin.cases h (φ n))
    (Fin.cases (space_mono hh (Nat.le_add_left ..)) fun j => space_mono (hφ n j) (Nat.le_add_right ..))
  refine ⟨∑ n, v n, Submodule.sum_mem _ fun n _ => space_mono (hv n) (le_of_eq (by ring)), ∑ n, c n, (Cyl _).sum few hc, ?_⟩
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← product, Fin.prod_univ_succ, eq, mul_comm]
  rfl

/-- An extension of the frame is a step of the protocol, because each of Bob's bits is a sum of two factors. -/
theorem Frame.Extends.step (next : F'.Extends F ρ Λ) (le : k ≤ F.k) (lt : F.k < k + 4) (large : 6 ≤ B) {v h : K → A × L.Row → F2}
    {i : K → ℕ} (hv : ∀ l, v l ∈ F.space k ρ) (hh : ∀ l, h l ∈ F.space (i l) ρ) :
    Step (Cyl withoutShort) (fun l => v l + h l) B (Λ + 1) (Alice F k ρ) (Alice F' k ρ) where
  keeps _ _ hg := alice_iff.2 ((alice_iff.1 hg).imp fun _ ⟨φ, hφ, eq⟩ => ⟨φ, fun j => next.keeps _ _ (hφ j), eq⟩)
  shares a g l hg := by
    obtain ⟨z, hz, c, hc, eq⟩ := next.times hg (hv l)
    obtain ⟨z', hz', c', hc', eq'⟩ := next.times hg (hh l)
    refine ⟨z + z', (Alice ..).mono (alice_of_space (add_mem hz hz') le lt) (le_trans (by omega) (Nat.mul_le_mul_right _ large)), ?_⟩
    rw [mul_add, eq, eq', add_add_add_comm z c, ← add_assoc (z + z'), ZModModule.add_self, zero_add]
    exact (Cyl _).mono ((Cyl _).add hc hc') (by omega)

/-- After five extensions, a product of up to B factors lies in the last space, up to cylinder intersections. -/
theorem product_in_last_space [Fintype K] {F₀ F₁ F₂ F₃ F₄ F₅ : Frame A L} (e₁ : F₁.Extends F₀ ρ Λ) (e₂ : F₂.Extends F₁ ρ Λ)
    (e₃ : F₃.Extends F₂ ρ Λ) (e₄ : F₄.Extends F₃ ρ Λ) (e₅ : F₅.Extends F₄ ρ Λ) (large : 10 ≤ B) (few : Fintype.card K ≤ B)
    {h : K → A × L.Row → F2} {i : K → ℕ} (h₀ : ∀ l, h l ∈ Via (F₀.sees (i l))) :
    ∃ v ∈ F₅.space F₄.k ((5 * B ^ 16 + 6) * ρ), ∃ c, (Cyl withoutShort).At (B ^ 16 * (Λ + 2) + 1) c ∧ ∏ l, h l = v + c := by
  have counts := And.intro e₁.count (And.intro e₂.count e₃.count)
  have shared (l) : ∃ v ∈ F₁.space F₀.k ρ, (Cyl withoutShort).At (Λ + 1) (v + h l) := by
    obtain ⟨v, hv, c, hc, eq⟩ := e₁.products (fun _ => i l) 0 (Fin.cases (h l) fun _ => 1) (Fin.cases (mem_space (h₀ l)) fun _ => one_mem_space)
    simp only [Fin.prod_univ_succ (n := 4), Fin.cases_zero, Fin.cases_succ, prod_const_one, mul_one] at eq
    exact ⟨v, space_mono hv (by omega), by rw [eq, ← add_assoc, ZModModule.add_self, zero_add]; exact (Cyl _).mono hc (by omega)⟩
  choose v v₁ bob using shared
  have h₁ (l) : h l ∈ F₁.space (i l) ρ := e₁.keeps _ _ (mem_space (h₀ l))
  have v₂ (l) := e₂.keeps _ _ (v₁ l)
  have h₂ (l) := e₂.keeps _ _ (h₁ l)
  obtain ⟨z, alice, hc⟩ := share_in_three_steps (v := v) large few
    (fun l => alice_of_space (F := F₁) (ρ := ρ) (a := 1) (space_mono (v₁ l) (by omega)) le_rfl (by omega)) bob
    (e₂.step (by omega) (by omega) (by omega) v₁ h₁) (e₃.step (by omega) (by omega) (by omega) v₂ h₂)
    (e₄.step (by omega) (by omega) (by omega) (fun l => e₃.keeps _ _ (v₂ l)) fun l => e₃.keeps _ _ (h₂ l)) fun x => ∏ l, x l
  rw [show (fun ω => ∏ l, (v l ω + (v l + h l) ω)) = ∏ l, h l from funext fun ω => by
    simp only [Pi.add_apply, CharTwo.add_cancel_left, Finset.prod_apply]] at hc
  obtain ⟨w, hw, c, hc', eq⟩ := e₅.times (i := 0) alice one_mem_space
  refine ⟨w, hw, c + (z + ∏ l, h l), (Cyl _).add ((Cyl _).mono hc' ?_) hc, ?_⟩
  · have := Nat.le_mul_of_pos_left Λ (show 0 < B ^ 16 from Nat.pow_pos (by omega))
    rw [mul_add]
    omega
  · rw [← add_assoc, ← eq, mul_one, ← add_assoc, ZModModule.add_self, zero_add]

end NearLinearGoldreich.Shortening
