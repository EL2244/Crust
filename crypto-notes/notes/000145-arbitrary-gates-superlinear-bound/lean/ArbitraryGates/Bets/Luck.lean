import ArbitraryGates.Bets.Restriction
import Shared.Probability.Basic

/-! # Betting on a few bits of information

Suppose that `E` bits of information about the input would let a small ordinary circuit compute a function. We cannot
compute these bits, but their most common value occurs on at least a `1 / 2 ^ E` fraction of the inputs. The circuit
that bets on this value is *lucky*. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear
variable {α β γ A U : Type} {r s s' E E' : ℕ}

/-- One copy of `f` for each element of `U`, on independent inputs. -/
def copies (U : Type) (f : α → β) (x : U → α) (u : U) : β := f (x u)

/-- An ordinary circuit of `s` gates outputs the value of `f` on at least a `1 / 2 ^ E` fraction of the inputs. -/
def Lucky [Bits α] [Bits β] [Finite α] [Nonempty α] (f : α → β) (s E : ℕ) : Prop :=
  ∃ guess : α → β, HasCirc guess s ∧ 1 / 2 ^ E ≤ (unif α).pr fun x => guess x = f x

/-- If one of `2 ^ r` bets wins whenever `P` holds, the best of them wins a `1 / 2 ^ r` fraction of the time. -/
theorem exists_best_bet [Fintype A] [Nonempty A] (μ : Law α) (few : Fintype.card A ≤ 2 ^ r) (P : α → Prop)
    (wins : A → α → Prop) (covers : ∀ x, P x → ∃ a, wins a x) : ∃ a, μ.pr P / 2 ^ r ≤ μ.pr (wins a) := by
  obtain ⟨a, -, best⟩ := exists_max_image univ (fun a => μ.pr (wins a)) univ_nonempty
  refine ⟨a, (div_le_iff₀' (by positivity)).2 ?_⟩
  calc μ.pr P ≤ μ.pr fun x => ∃ a, wins a x := μ.pr_mono covers
    _ ≤ Fintype.card A * μ.pr (wins a) := μ.pr_exists_le_card_mul_const fun b => best b (mem_univ b)
    _ ≤ 2 ^ r * μ.pr (wins a) := mul_le_mul_of_nonneg_right (by exact_mod_cast few) (μ.pr_nonneg _)

section
variable [Bits α] [Bits β] [Bits γ] {f g : α → β}

/-- Given `E` bits of information about the input, a circuit of `s` gates computes `f`. The information chooses the
circuit. -/
def HasCircGiven (f : α → β) (s E : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (G : A → α → β), Fintype.card A ≤ 2 ^ E ∧ (∀ a, HasCirc (G a) s) ∧ ∀ x, ∃ a, G a x = f x

theorem HasCircGiven.of_circuit (h : HasCirc f s) : HasCircGiven f s 0 :=
  ⟨Unit, inferInstance, fun _ => f, by simp, fun _ => h, fun _ => ⟨(), rfl⟩⟩

theorem HasCircGiven.finish (h : HasCircGiven f s E) (eq : ∀ x, g x = f x) (size : s ≤ s') (information : E ≤ E') :
    HasCircGiven g s' E' := by
  obtain ⟨A, _, G, few, cheap, right⟩ := h
  exact ⟨A, _, G, few.trans (Nat.pow_le_pow_right two_pos information), fun a => (cheap a).mono size,
    fun x => eq x ▸ right x⟩

/-- A second computation, on bits of the input and of the first result. -/
theorem HasCircGiven.next {δ : Type} [Bits δ] {g : γ → δ} (first : HasCircGiven f s E) (second : HasCircGiven g s' E')
    (argument : α × β → γ) (wiring : HasCirc argument 0 := by gates) :
    HasCircGiven (fun x => g (argument (x, f x))) (s + s') (E + E') := by
  obtain ⟨A, _, F, few, cheap, right⟩ := first
  obtain ⟨B, _, G, few', cheap', right'⟩ := second
  refine ⟨A × B, inferInstance, fun a x => G a.2 (argument (x, F a.1 x)), ?_,
    fun a => (cheap a.1).share ((cheap' a.2).comp wiring), fun x => ?_⟩
  · rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul few few'
  · obtain ⟨a, ha⟩ := right x
    obtain ⟨b, hb⟩ := right' (argument (x, f x))
    exact ⟨(a, b), by simp only [ha, hb]⟩

end

/-- **The bet.** On every input, one of `2 ^ r` maps agrees with `f`. We bet on the same map in all the copies `U`, and
then on `E` further bits that let these copies share their work. -/
theorem Lucky.of_bets [Bits α] [Finite α] [Nonempty α] [Strings β] [Fintype A] [Fintype U] {f : α → β}
    (g : A → (Idx α → Bool) → Idx β → Bool) (few : Fintype.card A ≤ 2 ^ r)
    (covers : ∀ x, ∃ a, g a (truthValues x) = truthValues (f x)) (cheap : ∀ a, HasCircGiven (copies U (g a)) s E) :
    Lucky (copies U f) s (Fintype.card U * r + E) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have : Nonempty A := (covers x₀).nonempty
  obtain ⟨a, common⟩ := exists_best_bet (unif α) few (fun _ => True) _ fun x _ => covers x
  obtain ⟨B, _, G, few', circuit, right⟩ := cheap a
  have : Nonempty B := (right fun _ _ => false).nonempty
  let guess (b : B) (x : U → α) (u : U) : β := ofTruthValues β (G b (fun u => truthValues (x u)) u)
  obtain ⟨b, often⟩ := exists_best_bet (unif (U → α)) few'
    (fun x => ∀ u, g a (truthValues (x u)) = truthValues (f (x u))) (fun b x => guess b x = copies U f x) fun x won =>
      (right fun u => truthValues (x u)).imp fun b hb => funext fun u => by simp [guess, hb, copies, won]
  refine ⟨guess b, ?_, le_trans ?_ often⟩
  · exact (IsProj.pi fun u => isProj_ofTruthValues.comp (IsProj.apply u)).comp_circ
      ((circuit b).comp_proj (IsProj.pi fun u => isProj_truthValues.comp (IsProj.apply u)))
  · rw [Law.pr_true] at common
    rw [pr_unif_forall fun x => g a (truthValues x) = truthValues (f x), pow_add, ← div_div, pow_mul', ← one_div_pow]
    gcongr

end ArbitraryGates
