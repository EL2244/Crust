import Foundations.Circuit.OnBits
import Foundations.Prob.XorLemma

/-! # From mildly unpredictable bits to pseudorandom strings -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

variable {Ω α : Type} [Finite Ω] [Nonempty Ω] [Bits α]

/-- **Lemma 9.3, the XOR lemma.** If small circuits that see a view often mispredict the bit y, then they cannot tell the sum of J
independent copies of y from its negation. The library proves this for a function of a uniform string; we let the bits of the coins
be the bits of the view. -/
theorem xor_lemma (view : Ω → α) (y : Ω → F2) {s M : ℕ} {η : ℝ} (M_pos : 0 < M) (nonneg : 0 ≤ η)
    (hard : ∀ C : α → F2, HasCirc C (M ^ 2 * (s + 1) + 16 * (2 * M ^ 2 + 3) ^ 3) → η ≤ (unif Ω).pr fun ω => C (view ω) ≠ y ω)
    (J : ℕ) :
    (law fun ω : Fin J → Ω => (fun τ => view (ω τ), ∑ τ, y (ω τ))) ≈[s, (1 - 2 * η) ^ J + J / M]
      law fun ω : Fin J → Ω => (fun τ => view (ω τ), ∑ τ, y (ω τ) + 1) := by
  letI : Bits Ω := Bits.comap view
  have shown : IsProj view := fun j => bit_mem_inputs (α := Ω) j
  have inapproximable : Inapproximable (M ^ 2 * (s + 1) + 16 * (2 * M ^ 2 + 3) ^ 3) η y := fun C small => by
    obtain ⟨F, circuit, same⟩ := small.exists_on_bits
    have onView : C = fun ω => F (bits (α := α) (view ω)) () := funext fun ω => (congrFun (same ω) ()).symm
    rw [onView]
    exact hard (fun a => F (bits (α := α) a) ())
      ((IsProj.apply (δ := fun _ : Idx F2 => F2) ()).comp_circ (circuit.comp_proj (IsProj.id (α := α)).bits))
  have := (inapproximable.sum M_pos nonneg J).indist.map_proj (f := fun p : (Fin J → Ω) × F2 => (fun τ => view (p.1 τ), p.2))
    ((IsProj.pi fun τ => shown.comp (by fun_prop)).prodMk IsProj.id.snd)
  rw [law_map, law_map] at this
  exact this

theorem indist_of_eq {X X' Y Y' : Ω → α} {s : ℕ} {ε ε' : ℝ} (h : law X ≈[s, ε] law Y) (left : ∀ ω, X ω = X' ω)
    (right : ∀ ω, Y ω = Y' ω) (le : ε ≤ ε') : law X' ≈[s, ε'] law Y' := by
  rw [← law_congr left, ← law_congr right]
  exact h.mono le_rfl le

/-- A string is pseudorandom if nobody notices when any one of its bits is flipped. -/
theorem indist_uniform_of_flips {ι : Type} [Fintype ι] [DecidableEq ι] {X : Ω → α} {Y : Ω → ι → F2} {s : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε)
    (flip : ∀ r, (law fun ω => (X ω, Y ω)) ≈[s, ε] law fun ω => (X ω, Y ω + Pi.single r 1)) :
    (law fun ω => (X ω, Y ω)) ≈[s, Fintype.card ι * ε] law fun p : Ω × (ι → F2) => (X p.1, p.2) := by
  have flipSet (S : Finset ι) :
      (law fun ω => (X ω, Y ω)) ≈[s, #S * ε] law fun ω => (X ω, Y ω + fun i => if i ∈ S then 1 else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      refine indist_of_eq (Indist.refl (law fun ω => (X ω, Y ω))) (fun _ => rfl) (fun ω => ?_) (by simp)
      exact congrArg (Prod.mk _) (funext fun i => by simp)
    | insert r S new ih =>
      have next := (flip r).map_shift (f := fun p : α × (ι → F2) => (p.1, p.2 + fun i => if i ∈ S then 1 else 0))
        (IsShift.id.fst.prodMk (IsShift.id.snd.add_const _))
      rw [law_map, law_map] at next
      refine indist_of_eq (ih.trans next) (fun _ => rfl) (fun ω => ?_) ?_
      · exact congrArg (Prod.mk _) (funext fun i => by by_cases h : i = r <;> simp [h, new])
      · rw [card_insert_of_notMem new]; push_cast; linarith
  have flipAny (u : ι → F2) : (law fun ω => (X ω, Y ω)) ≈[s, Fintype.card ι * ε] law fun ω => (X ω, Y ω + u) := by
    have ones : (fun i => if i ∈ univ.filter (u · = 1) then (1 : F2) else 0) = u := funext fun i => by
      rcases F2.eq_zero_or_one (u i) with h | h <;> simp [h]
    have := flipSet (univ.filter (u · = 1))
    rw [ones] at this
    exact this.mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) nonneg)
  have := Indist.law_prod' (X := fun p : Ω × (ι → F2) => (X p.1, Y p.1)) (Y := fun p : Ω × (ι → F2) => (X p.1, Y p.1 + p.2)) flipAny
  rwa [law_fst fun ω => (X ω, Y ω),
    show (law fun p : Ω × (ι → F2) => (X p.1, Y p.1 + p.2)) = law fun p : Ω × (ι → F2) => (X p.1, p.2) from
      law_comp_snd (fun ω => law_add_left (Y ω)) fun p => (X p.1, p.2)] at this

end CircuitMinimization
