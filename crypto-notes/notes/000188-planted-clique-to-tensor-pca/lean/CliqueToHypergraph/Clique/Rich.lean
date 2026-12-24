import CliqueToHypergraph.Circuits.Tactic

/-!
# Listing rich sets

A set is rich if the clique is large inside it, relative to the square root of its size. The reduction tries many things
and lists a set for each. It is enough that one of these sets is rich.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- The set `V` contains at least `√(T |V|)` vertices of `Y`. -/
def Rich {R : Type} [DecidableEq R] (T : ℝ) (Y V : Finset R) : Prop :=
  V.Nonempty ∧ T * V.card ≤ ((V ∩ Y).card : ℝ) ^ 2

theorem Rich.mono {R : Type} [DecidableEq R] {T T' : ℝ} {Y Y' V : Finset R} (h : Rich T Y V) (hT : T' ≤ T)
    (hY : Y ⊆ Y') : Rich T' Y' V :=
  ⟨h.1, by grw [hT, h.2, hY]⟩

/-- A set with at least `k / 2` vertices of the clique, and few others, is rich. -/
theorem rich_of_few_outside {R : Type} [DecidableEq R] {T k : ℝ} {Y V : Finset R} (hT : 0 < T) (large : 4 * T ≤ k)
    (inside : k / 2 ≤ (V ∩ Y).card) (outside : (V \ Y).card ≤ k ^ 2 / (8 * T)) : Rich T Y V := by
  have size : (V.card : ℝ) = (V \ Y).card + (V ∩ Y).card := mod_cast (card_sdiff_add_card_inter V Y).symm
  refine ⟨card_pos.1 (Nat.cast_pos (α := ℝ).1 (by linarith [Nat.cast_nonneg (α := ℝ) (V \ Y).card])), ?_⟩
  rw [le_div_iff₀ (by positivity)] at outside
  rw [size]
  nlinarith only [hT, large, inside, outside]

/-- The set of vertices whose bit is set. -/
def marked {n : ℕ} (V : Fin n → Bool) : Finset (Fin n) := univ.filter fun v => V v

@[simp] theorem mem_marked {n : ℕ} {V : Fin n → Bool} {v : Fin n} : v ∈ marked V ↔ V v := by simp [marked]

variable {X X' ι : Type} [Bits X] [Bits X'] [Fintype ι] {n s t : ℕ} {T : ℝ}

/-- A random circuit of size `s` lists at most `s` sets, and `win x Y` is the probability that, on the input `x`, one of
them is rich for `Y`. The circuit does not know `Y`. -/
def Lists (s : ℕ) (T : ℝ) (win : X → Finset (Fin n) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (list : X → Law (ι → Fin n → Bool)), Fintype.card ι ≤ s ∧ RandomCirc s list ∧
    ∀ x Y, win x Y = (list x).pr fun V => ∃ i, Rich T Y (marked (V i))

/-- A list of one set. -/
theorem RandomCirc.lists {K : X → Law (Fin n → Bool)} (h : RandomCirc s K) (T : ℝ) :
    Lists (s + 1) T fun x Y => (K x).pr fun V => Rich T Y (marked V) :=
  ⟨Unit, inferInstance, fun x => (K x).map fun V _ => V, by simp,
    (h.map (localCirc_wires (by fun_prop))).mono (by omega), fun x Y => by simp⟩

namespace Lists

variable {win : X → Finset (Fin n) → ℝ}

theorem mono (h : Lists s T win) (le : s ≤ t) : Lists t T win :=
  let ⟨ι, _, list, few, small, e⟩ := h
  ⟨ι, _, list, few.trans le, small.mono le, e⟩

theorem nonneg (h : Lists s T win) (x : X) (Y : Finset (Fin n)) : 0 ≤ win x Y :=
  let ⟨_, _, _, _, _, e⟩ := h
  (Law.pr_nonneg _ _).trans (e x Y).ge

theorem le_one (h : Lists s T win) (x : X) (Y : Finset (Fin n)) : win x Y ≤ 1 :=
  let ⟨_, _, _, _, _, e⟩ := h
  (e x Y).trans_le (Law.pr_le_one _ _)

/-- Preparing the input with another random circuit. -/
theorem after (h : Lists s T win) {K : X' → Law X} (hK : RandomCirc t K) :
    Lists ((4 * s + 3) * (t + 1)) T fun x Y => (K x).ex (win · Y) := by
  obtain ⟨ι, _, list, few, small, e⟩ := h
  exact ⟨ι, inferInstance, fun x => (K x).bind list, few.trans (by rw [mul_add_one]; omega),
    (hK.bind (small.call (localCirc_wires IsProj.id.snd))).mono (Nat.mul_le_mul_right _ (by omega)),
    fun x Y => Law.ex_congr _ fun _ => e _ Y⟩

/-- Trying every guess does as well as the best guess. -/
theorem every {win : ι → X → Finset (Fin n) → ℝ} (h : ∀ k, Lists s T (win k)) :
    ∃ best, Lists ((Fintype.card ι + 1) * s) T best ∧ ∀ k x Y, win k x Y ≤ best x Y := by
  choose κ _ list few small e using h
  choose C small outputs using small
  refine ⟨_, ⟨Σ k, κ k, inferInstance, fun x => (Law.pi C).map fun f j => f j.1 x j.2, ?_, ?_, fun _ _ => rfl⟩,
    fun k x Y => ?_⟩
  · rw [Fintype.card_sigma, add_one_mul]
    exact (sum_le_sum fun k _ => few k).trans (by simp)
  · exact (RandomCirc.mix_support _ fun f hf => .pure <| .pi fun j =>
      localCirc_apply (small j.1 _ (Law.mem_support_pi.1 hf j.1)) j.2).mono (Nat.le_mul_of_pos_left _ (by omega))
  · rw [e, outputs, Law.pr_map, Law.pr_map, ← Law.pr_pi_apply C k]
    exact Law.pr_mono _ fun f ⟨i, hi⟩ => ⟨⟨k, i⟩, hi⟩

/-- Someone who knows `Y` can tell whether the list has succeeded. -/
theorem tossable : ∃ K : ℕ, ∀ (X : Type) [Bits X] (n Z : ℕ) (T : ℝ) (win : X → Finset (Fin n) → ℝ), 2 ≤ Z → n ≤ Z →
    Lists Z T win → ∀ Y, Tossable (Z ^ K) (win · Y) := by
  classical
  apply Exists.intro
  rintro X _ n Z T win hZ hn ⟨ι, _, list, few, small, e⟩ Y
  have rich (V : Fin n → Bool) : Rich T Y (marked V) ↔
      (∃ v, V v = true) ∧ T * (marked V).card ≤ (((marked V).filter (· ∈ Y)).card : ℝ) ^ 2 := by
    simp only [Rich, filter_mem_eq_inter, Finset.Nonempty, mem_marked]
  simp only [e, rich]
  simp only [Law.pr_eq, marked]
  apply Tossable.mono
  · apply Tossable.ex small
    apply EasyReal.tossable
    · easy_rules
    · intro _; split_ifs <;> simp
  · poly_size

end Lists

end CliqueToHypergraph
