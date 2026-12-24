import Shared.Probability.Basic
import Shared.Cryptography.Ideal.Simulation
import SemiHonest.Definitions

/-!
# What can be done with few queries

The proofs describe a randomized algorithm by what it does on each oracle, and check separately that few queries suffice.
`Cheap` is for algorithms with any output, and `CheapTest` for the probability that an algorithm accepts.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography

variable {Z V α β : Type} {m n : ℕ}

/-- Some randomized algorithm with at most `n` queries has the output distribution `F H` on every oracle `H`. -/
def Cheap (n : ℕ) (F : (Z → V) → Law α) : Prop :=
  ∃ A : Law (QueryAlg Z V α), (∀ a ∈ A.support, a.AtMost n) ∧ ∀ H, F H = A.map (·.run H)

/-- Some randomized algorithm with at most `n` queries accepts every oracle `H` with probability `g H`. -/
def CheapTest (n : ℕ) (g : (Z → V) → ℝ) : Prop := ∃ F : (Z → V) → Law Bool, Cheap n F ∧ ∀ H, g H = (F H).pr (· = true)

/-- Repeated queries are free, because their answers can be remembered. -/
theorem hasQueries_of_card_le [Nonempty V] {A : QueryAlg Z V α} (h : ∀ H, (A.asked H).toFinset.card ≤ n) :
    HasQueries (A.run ·) n := by
  have : Nonempty α := ⟨A.run fun _ => Classical.arbitrary V⟩
  obtain ⟨B, irr, -, same⟩ := A.exists_irredundant .univ
  refine (HasQueries.of_length_le (A := B) fun H => ?_).congr fun H => (same H trivial).1
  rw [← List.toFinset_card_of_nodup (irr.nodup H)]
  exact (Finset.card_le_card fun z hz => by simpa using (same H trivial).2.subset (by simpa using hz)).trans (h H)

namespace Cheap
variable {F : (Z → V) → Law α}

theorem mono (h : Cheap m F) (le : m ≤ n) : Cheap n F :=
  let ⟨A, few, e⟩ := h; ⟨A, fun a ha => (few a ha).mono le, e⟩

theorem congr {G : (Z → V) → Law α} (h : Cheap n F) (e : ∀ H, F H = G H) : Cheap n G := funext e ▸ h

theorem of_hasQueries {f : (Z → V) → α} (h : HasQueries f n) : Cheap n fun H => .pure (f H) :=
  let ⟨A, few, e⟩ := h; ⟨.pure A, by simpa, by simp [e]⟩

/-- Coins are free. -/
theorem mix (μ : Law β) {F : β → (Z → V) → Law α} (h : ∀ b, Cheap n (F b)) : Cheap n fun H => μ.bind (F · H) := by
  choose A few e using h
  refine ⟨μ.bind A, fun a ha => ?_, by simp [e]⟩
  obtain ⟨b, -, hb⟩ := Law.mem_support_bind.1 ha
  exact few b a hb

theorem const (μ : Law α) : Cheap n fun _ : Z → V => μ :=
  (mix μ fun a => of_hasQueries (.const a)).congr fun _ => μ.bind_pure

/-- The algorithm can be run against another oracle, each of whose answers costs at most `c` queries. -/
theorem comp {Z' V' : Type} {c : ℕ} {C : (Z' → V') → Z → V} (h : Cheap n F) (hC : ∀ z, HasQueries (C · z) c) :
    Cheap (n * c) fun H => F (C H) := by
  obtain ⟨A, few, e⟩ := h
  choose B fewB eB using hC
  refine ⟨A.map (·.subst B), fun a ha => ?_, by simp [e, eB]⟩
  obtain ⟨b, hb, rfl⟩ := Law.mem_support_map.1 ha
  exact (few b hb).subst fewB

variable [Finite V]

theorem ask (z : Z) {F : V → (Z → V) → Law α} (h : ∀ v, Cheap n (F v)) : Cheap (n + 1) fun H => F (H z) H := by
  choose A few e using h
  refine ⟨(Law.pi A).map (.ask z), fun a ha => ?_, fun H => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Law.mem_support_map.1 ha
    exact fun v => few v _ (Law.mem_support_pi.1 hk v)
  · simp only [e]
    ext φ
    exact (Law.ex_pi_apply A (H z) fun a => φ (a.run H)).symm

/-- The costs of two algorithms in sequence add up. -/
theorem bind {G : α → (Z → V) → Law β} (hF : Cheap m F) (hG : ∀ a, Cheap n (G a)) :
    Cheap (m + n) fun H => (F H).bind (G · H) := by
  have tree (a : QueryAlg Z V α) : ∀ m, a.AtMost m → Cheap (m + n) fun H => G (a.run H) H := by
    induction a with
    | ret a => exact fun m _ => (hG a).mono (by omega)
    | ask z k ih =>
      rintro (_ | m) h
      · exact h.elim
      · exact (ask z fun v => ih v m (h v)).mono (by omega)
  obtain ⟨A, few, e⟩ := hF
  obtain ⟨a₀, h₀⟩ := A.support_nonempty
  refine (mix A fun a => tree (if a ∈ A.support then a else a₀) m (few _ (by split_ifs <;> assumption))).congr fun H => ?_
  rw [e, Law.map_bind]
  exact A.bind_congr_support fun a ha => by rw [ite_eq_left ha]

theorem map (h : Cheap n F) (f : α → β) : Cheap n fun H => (F H).map f := h.bind (n := 0) fun a => const (.pure (f a))

/-- Run an algorithm, and then a test that depends on its output. -/
theorem test {g : α → (Z → V) → ℝ} (hF : Cheap m F) (hg : ∀ a, CheapTest n (g a)) :
    CheapTest (m + n) fun H => (F H).ex (g · H) := by
  choose G cheap e using hg
  exact ⟨_, hF.bind cheap, by simp [e]⟩

end Cheap

namespace CheapTest
variable {g g' : (Z → V) → ℝ}

theorem nonneg (h : CheapTest n g) (H : Z → V) : 0 ≤ g H := let ⟨_, _, e⟩ := h; e H ▸ Law.pr_nonneg _ _

theorem le_one (h : CheapTest n g) (H : Z → V) : g H ≤ 1 := let ⟨_, _, e⟩ := h; e H ▸ Law.pr_le_one _ _

theorem mono (h : CheapTest m g) (le : m ≤ n) : CheapTest n g := let ⟨F, cheap, e⟩ := h; ⟨F, cheap.mono le, e⟩

theorem congr (h : CheapTest n g) (e : ∀ H, g H = g' H) : CheapTest n g' := funext e ▸ h

theorem const {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : CheapTest n fun _ : Z → V => c :=
  ⟨_, .const (coin c), fun _ => by simp [Law.pr_eq, coin, Law.ex_ofFinset, h0, h1]⟩

theorem mix (μ : Law β) {g : β → (Z → V) → ℝ} (h : ∀ b, CheapTest n (g b)) : CheapTest n fun H => μ.ex (g · H) := by
  choose G cheap e using h
  exact ⟨_, .mix μ cheap, by simp [e]⟩

theorem comp {Z' V' : Type} {c : ℕ} {C : (Z' → V') → Z → V} (h : CheapTest n g) (hC : ∀ z, HasQueries (C · z) c) :
    CheapTest (n * c) fun H => g (C H) := let ⟨_, cheap, e⟩ := h; ⟨_, cheap.comp hC, fun _ => e _⟩

variable [Finite V]

/-- Run a deterministic algorithm, and then a test that depends on its output. -/
theorem after {f : (Z → V) → α} {g : α → (Z → V) → ℝ} (hf : HasQueries f m) (hg : ∀ a, CheapTest n (g a)) :
    CheapTest (m + n) fun H => g (f H) H := (Cheap.of_hasQueries hf).test hg

/-- Run one test, and then one of two others according to its verdict. -/
theorem branch {yes no : (Z → V) → ℝ} (h : CheapTest m g) (hy : CheapTest n yes) (hn : CheapTest n no) :
    CheapTest (m + n) fun H => g H * yes H + (1 - g H) * no H := by
  obtain ⟨F, cheap, e⟩ := h
  refine (cheap.test (n := n) (g := fun b H => if b = true then yes H else no H) fun b => ?_).congr fun H => ?_
  · cases b <;> simpa
  · rw [e, Law.ex_ite]

theorem mul (h : CheapTest m g) (h' : CheapTest n g') : CheapTest (m + n) fun H => g H * g' H :=
  (h.branch h' (const le_rfl zero_le_one)).congr (by simp)

theorem one_sub (h : CheapTest n g) : CheapTest n fun H => 1 - g H :=
  (h.branch (n := 0) (const le_rfl zero_le_one) (const zero_le_one le_rfl)).congr (by simp)

end CheapTest

/-- Two experiments that look alike to deterministic algorithms look alike to all tests, since the best coins can be
fixed. -/
theorem LookAlike.test {δ : ℝ} {μ ν : Law ((Z → V) × α)} (h : LookAlike n δ μ ν) {g : α → (Z → V) → ℝ}
    (hg : ∀ a, CheapTest n (g a)) : |(μ.ex fun w => g w.2 w.1) - ν.ex fun w => g w.2 w.1| ≤ δ := by
  choose F cheap e using hg
  choose A few eA using cheap
  let seen := (μ.support ∪ ν.support).image Prod.snd
  let D (d : seen → QueryAlg Z V Bool) (a : α) : QueryAlg Z V Bool := if h : a ∈ seen then d ⟨a, h⟩ else .ret false
  have average (ρ : Law ((Z → V) × α)) (sub : ρ.support ⊆ μ.support ∪ ν.support) : (ρ.ex fun w => g w.2 w.1) =
      (Law.pi fun a : seen => A a).ex fun d => ρ.pr fun w => (D d w.2).run w.1 = true := by
    simp only [Law.pr_eq]
    rw [Law.ex_comm]
    refine ρ.ex_congr_support fun w hw => ?_
    have mem : w.2 ∈ seen := Finset.mem_image_of_mem _ (sub hw)
    simp only [D, dite_eq_left mem, e, eA, Law.pr_eq, Law.ex_map]
    exact (Law.ex_pi_apply (fun a : seen => A a) ⟨w.2, mem⟩ fun d => if d.run w.1 = true then 1 else 0).symm
  rw [average μ Finset.subset_union_left, average ν Finset.subset_union_right, ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun d hd => h (D d) fun a => ?_)
  simp only [D]
  split_ifs
  · exact few _ _ (Law.mem_support_pi.1 hd _)
  · trivial

end SemiHonest
