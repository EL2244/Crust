import WhiteBox.Separation.Machines
import WhiteBox.Separation.Worlds

/-!
# An adversary with the helper is still insensitive (Lemma 8.5, summed over the queries)

The content of a cell can be drawn at the moment when it is first requested. An experiment that is run in this way depends
on `Γ` alone, and each of its queries is insensitive. We call such an experiment *stable*.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter Shared

variable {Cell α β : Type} [Coded Cell]

/-- An experiment with the oracle `Γ` and the helper's cells. -/
abbrev Experiment (Cell α : Type) : Type := Answers → (Cell → Oracle) → Law α

/-- Whichever cells are already `known`, an insensitive experiment `m` produces the outcome of `X` and a longer list of known
cells, after which the remaining cells are still fresh. -/
def Helper.Stable (h : Helper Cell) (X : Experiment Cell α) (K : ℕ) : Prop :=
  ∀ (N : ℕ) (known : List (Cell × Oracle)), ∃ m : Answers → Law (α × List (Cell × Oracle)), Insensitive m K ∧
    ∀ Γ (φ : α → (Cell → Oracle) → ℝ), ((h.law N Γ).ex fun B => (X Γ (patch known B)).ex (φ · (patch known B))) =
      (m Γ).ex fun y => (h.law N Γ).ex fun B => φ y.1 (patch y.2 B)

namespace Helper.Stable
variable {h : Helper Cell} {X : Experiment Cell α} {K K' : ℕ}

theorem insensitive (stable : h.Stable X K) (N : ℕ) (known : List (Cell × Oracle)) :
    Insensitive (fun Γ => (h.law N Γ).bind fun B => X Γ (patch known B)) K := by
  obtain ⟨m, hm, same⟩ := stable N known
  convert hm.map Prod.fst using 2 with Γ
  exact Law.ext' fun φ => by simpa using same Γ fun a _ => φ a

theorem of_insensitive {m : Answers → Law α} (hm : Insensitive m K) : h.Stable (fun Γ _ => m Γ) K :=
  fun N known => ⟨_, hm.map (·, known), fun Γ _ => (h.law N Γ).ex_comm (m Γ) _⟩

theorem const (μ : Law α) : h.Stable (fun _ _ => μ) K := of_insensitive (.const μ)

theorem mono (stable : h.Stable X K) (le : K ≤ K') : h.Stable X K' :=
  fun N known => (stable N known).imp fun _ hm => ⟨hm.1.mono le, hm.2⟩

protected theorem bind {Y : α → Experiment Cell β} (first : h.Stable X K) (second : ∀ a, h.Stable (Y a) K') :
    h.Stable (fun Γ B => (X Γ B).bind (Y · Γ B)) (K + K') := fun N known => by
  obtain ⟨m, hm, same⟩ := first N known
  choose m' hm' same' using fun y : α × List (Cell × Oracle) => second y.1 N y.2
  exact ⟨_, hm.bind hm', fun Γ φ => (same Γ fun a B => (Y a Γ B).ex (φ · B)).trans ((m Γ).ex_congr fun y => same' y Γ φ)⟩

protected theorem map (stable : h.Stable X K) (f : α → β) : h.Stable (fun Γ B => (X Γ B).map f) K :=
  stable.bind (K' := 0) fun a => const (.pure (f a))

protected theorem prod {Y : Experiment Cell β} (first : h.Stable X K) (second : h.Stable Y K') :
    h.Stable (fun Γ B => (X Γ B).prod (Y Γ B)) (K + K') := first.bind fun a => second.map (a, ·)

/-- Coins are free. -/
theorem coins (μ : Law α) {Y : α → Experiment Cell β} (stable : ∀ a ∈ μ.support, h.Stable (Y a) K) :
    h.Stable (fun Γ B => μ.bind (Y · Γ B)) K := by
  classical
  obtain ⟨a₀, mem⟩ := μ.support_nonempty
  have := (const (h := h) (K := 0) μ).bind fun a => stable (if a ∈ μ.support then a else a₀) (by split_ifs <;> assumption)
  rw [Nat.zero_add] at this
  convert this using 3
  exact μ.bind_congr_support fun a ha => by rw [ite_eq_left ha]

/-- A query to `Γ`. -/
theorem query {q : Query BitString} (small : q.size ≤ K) : h.Stable (fun Γ _ => .pure (Γ q)) K :=
  of_insensitive ((Insensitive.query q).mono small)

/-- A query to the helper. -/
theorem cell {c : Cell} (hc : ∀ N, Insensitive (h.answer N c) K) : h.Stable (fun _ B => .pure (B c)) K := fun N known => by
  classical
  have marginal : Insensitive (fun Γ => (h.law N Γ).map (· c)) K := by
    by_cases short : c ∈ upToLength Cell N
    · simpa only [Helper.law, piOn_map_of_mem short] using hc N
    · simpa only [Helper.law, piOn_map_of_notMem short] using Insensitive.const _
  refine ⟨_, marginal.map fun r => (patch known (fun _ => r) c, known ++ [(c, r)]), fun Γ φ =>
    (isProduct_piOn.ex_update c _).trans (Law.ex_congr ((h.law N Γ).map (· c)) fun r => Law.ex_congr _ fun B => ?_)⟩
  exact congrArg₂ φ (by simp [patch]) (patch_concat ..).symm

/-- A decision tree whose queries are stable. -/
theorem run {Q R : Type} {A : QueryAlg Q R α} {cost : Q → ℕ} {O : Answers → (Cell → Oracle) → Q → R}
    (cheap : A.CostsAtMost cost K)
    (stable : ∀ q, h.Stable (fun Γ B => .pure (O Γ B q)) (cost q)) : h.Stable (fun Γ B => .pure (A.run (O Γ B))) K := by
  induction A generalizing K with
  | ret a => exact const (h := h) (.pure a)
  | ask q k ih => exact ((stable q).bind fun r => ih r (cheap.2 r)).mono (Nat.add_sub_cancel' cheap.1).le

end Helper.Stable

/-! ## Polynomial-query adversaries -/

/-- The adversary's oracle. -/
def both (Γ : Answers) (B : Cell → Oracle) : Oracle := (bitOracle Γ).join (breakOracle B)

/-- A question to the helper is about one cell, or it is malformed. -/
theorem breakOracle_cases (Cell : Type) [Coded Cell] (z : BitString) :
    (∃ x : Cell × BitString, encode x = z) ∨ ∀ B : Cell → Oracle, breakOracle B z = false :=
  or_iff_not_imp_left.2 fun malformed B => by
    rw [breakOracle, decide_eq_false_iff_not]
    exact fun ⟨x, same, _⟩ => malformed ⟨x, same⟩

theorem Helper.stable_both (h : Helper Cell) :
    ∃ c, ∀ z, h.Stable (fun Γ B => .pure (both Γ B z)) (z.length + (z.length + 1) ^ c) := by
  obtain ⟨K, ⟨c, hc⟩, insensitive⟩ := h.insensitive
  refine ⟨c, fun | [] => .const (.pure false) | false :: z => ?_ | true :: z => ?_⟩
  · have := Stable.run (h := h) (O := fun Γ _ => Γ) (costsAtMost_readBit z) fun _ => .query le_rfl
    simp only [run_readBit] at this
    exact this.mono ((Nat.le_succ _).trans (Nat.le_add_right ..))
  obtain ⟨⟨cell, x⟩, rfl⟩ | malformed := breakOracle_cases Cell z
  · simp only [both, Oracle.join, breakOracle_encode]
    refine ((Stable.cell (insensitive · cell)).map (· x)).mono ((hc cell).trans (le_add_left (Nat.pow_le_pow_left ?_ c)))
    exact Nat.succ_le_succ (((Tree.size_fst_le (enc (cell, x))).trans (codeLength_eq _).ge).trans (Nat.le_succ _))
  · simp only [both, Oracle.join, malformed]
    exact .const _

variable [Primcodable α] [Coded α] [Coded β]

/-- With given coins, an adversary is a stable experiment on inputs of polynomial length. -/
theorem Helper.exists_stable_run (h : Helper Cell) (A : QueryAdversary α β) {n : ℕ → ℕ} (hn : PolyBounded n) :
    ∃ K, PolyBounded K ∧ ∀ t x ρ, codeLength x ≤ n t → ρ.length = A.coins x →
      h.Stable (fun Γ B => .pure (A.run (both Γ B) (x, ρ))) (K t) := by
  obtain ⟨c, one⟩ := h.stable_both
  obtain ⟨d, cost⟩ := A.cost
  refine ⟨fun t => (n t + 1) ^ d * ((n t + 1) ^ d + ((n t + 1) ^ d + 1) ^ c), by fun_prop, fun t x ρ short hρ => ?_⟩
  have bound (l : List Bool) (few : l.length ≤ A.rounds (x, ρ)) :=
    (cost x ρ l hρ few).trans (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) d)
  simp only [← run_decisionTree]
  refine .run ((costsAtMost_decisionTree fun l few => ?_).mono
    (Nat.mul_le_mul_right _ (by have := bound [] (Nat.zero_le _); omega))) one
  have : (A.query (x, ρ) l).length ≤ (n t + 1) ^ d := by have := bound l few.le; omega
  exact Nat.add_le_add this (Nat.pow_le_pow_left (Nat.succ_le_succ this) c)

/-- On inputs of polynomial length, an adversary is a stable experiment with a polynomial bound. -/
theorem Helper.exists_stable (h : Helper Cell) (A : QueryAdversary α β) {n : ℕ → ℕ} (hn : PolyBounded n) :
    ∃ K, PolyBounded K ∧ ∀ t, ∃ X : α → Experiment Cell β, (∀ x, h.Stable (X x) (K t)) ∧
      ∀ x, codeLength x ≤ n t → ∀ Γ B, A.result (both Γ B) x = X x Γ B := by
  obtain ⟨K, hK, stable⟩ := h.exists_stable_run A hn
  refine ⟨K, hK, fun t => ⟨fun x Γ B => A.result (if codeLength x ≤ n t then both Γ B else fun _ => false) x, fun x => ?_,
    fun x short _ _ => by simp only [ite_eq_left short]⟩⟩
  by_cases short : codeLength x ≤ n t <;> simp only [short, ite_true, ite_false]
  · exact .coins (randomString (A.coins x)) (Y := fun ρ Γ B => .pure (A.run (both Γ B) (x, ρ)))
      fun ρ hρ => stable t x ρ short (mem_support_randomString.1 hρ)
  · exact .const _

theorem isLocallyConstant_both : ∀ z, IsLocallyConstant fun w : Oracles Cell => both w.1 w.2 z
  | [] => .const false
  | false :: z => by
    simpa only [run_readBit, both, Oracle.join] using
      isLocallyConstant_run (readBit z) (isLocallyConstant_answer (Cell := Cell))
  | true :: z => by
    obtain ⟨⟨c, y⟩, rfl⟩ | malformed := breakOracle_cases Cell z
    · simpa only [both, Oracle.join, breakOracle_encode] using isLocallyConstant_cell c y
    · exact .of_constant _ fun w w' => (malformed w.2).trans (malformed w'.2).symm

/-- An adversary reads only finitely many answers. -/
theorem isLocallyConstant_result (A : QueryAdversary α β) {x : Oracles Cell → α} (hx : IsLocallyConstant x) :
    IsLocallyConstant fun w : Oracles Cell => A.result (both w.1 w.2) (x w) := by
  refine hx.select (fun x w => A.result (both w.1 w.2) x) fun x => isLocallyConstant_map _ fun ρ => ?_
  simp only [← run_decisionTree]
  exact isLocallyConstant_run _ isLocallyConstant_both

end WhiteBox.Separation
