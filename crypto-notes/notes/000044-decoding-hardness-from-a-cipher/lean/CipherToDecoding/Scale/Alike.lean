import CipherToDecoding.Scale.Easy
import Shared.Cryptography.Indist
import Shared.Probability.Coupling

/-!
# Indistinguishability and hardness at a scale

The rules of Section 10.1. A hypothesis "for every choice of `a` as a function of `s`" lets a reduction build `a` into
its circuit, and hybrid arguments may have any feasible number of steps.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter

variable {A J X Y X' Y' : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Bits (X' s)] [∀ s, Bits (Y' s)]

/-- A quantity that is negligible for every easy map is negligible for all circuits of a given feasible size at once. -/
theorem eventually_forall_circuits [∀ s, Nonempty (Y s)] {ε : ∀ s, (X s → Y s) → ℝ}
    (h : ∀ D, Easy D → Negl fun s => ε s (D s)) {S : ℕ → ℕ} (hS : Feasible S) (pos : ∀ᶠ s in atTop, 0 < S s) :
    ∀ᶠ s in atTop, ∀ D, HasCirc D (S s) → ε s D ≤ 1 / S s := by
  refine eventually_forall_of_choices (fun s => ⟨fun _ => Classical.arbitrary _, (IsProj.const _).hasCirc⟩)
    fun D hD => ?_
  filter_upwards [h D (.of_circ hD hS) S hS, pos] with s h pos
  rwa [le_div_iff₀' (by exact_mod_cast pos)]

/-! ## Indistinguishability -/

/-- Circuits of feasible size tell `μ` from `ν` only with negligible advantage. -/
def Alike (μ ν : ∀ s, Law (X s)) : Prop :=
  ∀ D : ∀ s, X s → F2, Easy D → Negl fun s => |(μ s).pr (D s · = 1) - (ν s).pr (D s · = 1)|

@[inherit_doc] scoped infix:50 " ≋ " => Alike

namespace Alike
variable {μ ν π μ' ν' : ∀ s, Law (X s)}

theorem indist (h : μ ≋ ν) {S : ℕ → ℕ} (hS : Feasible S) (pos : ∀ᶠ s in atTop, 0 < S s) :
    ∀ᶠ s in atTop, μ s ≈[S s, 1 / S s] ν s :=
  eventually_forall_circuits (Y := fun _ => F2) (ε := fun s D => |(μ s).pr (D · = 1) - (ν s).pr (D · = 1)|) h hS pos

/-- Indistinguishability from concrete bounds, which may lose a feasible factor `m`. -/
theorem of_indist {m : ℕ → ℕ} (hm : Feasible m)
    (h : ∀ S, Feasible S → (∀ s, 0 < S s) → ∀ᶠ s in atTop, μ s ≈[S s, m s / S s] ν s) : μ ≋ ν := by
  rintro D ⟨S, hS, hD⟩ T hT
  filter_upwards [h (fun s => S s + T s * m s + 1) (by feasible) fun _ => Nat.succ_pos _, hD] with s h hD
  refine (mul_le_mul_of_nonneg_left (h _ (hD.mono (by omega))) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_one (by positivity)]
  exact_mod_cast (by omega : T s * m s ≤ S s + T s * m s + 1)

theorem of_close {ε : ℕ → ℝ} (hε : Negl ε) (h : ∀ᶠ s in atTop, Close (ε s) (μ s) (ν s)) : μ ≋ ν :=
  fun _ _ => hε.of_le (h.mono fun _ h => h _)

theorem of_eventually_eq (h : ∀ᶠ s in atTop, μ s = ν s) : μ ≋ ν := of_close .zero (h.mono fun _ h => .of_eq h le_rfl)

theorem of_eq (h : ∀ s, μ s = ν s) : μ ≋ ν := of_eventually_eq (.of_forall h)

theorem symm (h : μ ≋ ν) : ν ≋ μ := fun D hD => (h D hD).mono fun _ => (abs_sub_comm _ _).le

theorem trans (h : μ ≋ ν) (h' : ν ≋ π) : μ ≋ π := fun D hD => ((h D hD).add (h' D hD)).mono fun _ => abs_sub_le _ _ _

instance : Trans (Alike (X := X)) Alike Alike := ⟨trans⟩

theorem congr (h : μ ≋ ν) (left : ∀ s, μ' s = μ s) (right : ∀ s, ν' s = ν s) : μ' ≋ ν' := by
  rwa [funext left, funext right]

theorem map (h : μ ≋ ν) {f : ∀ s, X s → Y s} (hf : Easy f) : (fun s => (μ s).map (f s)) ≋ fun s => (ν s).map (f s) :=
  fun _ hD => by simpa only [Law.pr_map] using h _ (hD.comp hf)

/-- At each scale, two laws are either equal or a given indistinguishable pair. -/
theorem or_eq (h : μ ≋ ν) (cases : ∀ s, μ' s = ν' s ∨ μ' s = μ s ∧ ν' s = ν s) : μ' ≋ ν' := by
  refine fun D hD => (h D hD).mono fun s => ?_
  rcases cases s with same | ⟨left, right⟩
  · rw [same, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [left, right]

/-- An independent draw can be fixed. -/
theorem bind (ρ : ∀ s, Law (A s)) {f g : ∀ s, A s → Law (X s)}
    (h : ∀ a : ∀ s, A s, (∀ s, a s ∈ (ρ s).support) → (fun s => f s (a s)) ≋ fun s => g s (a s)) :
    (fun s => (ρ s).bind (f s)) ≋ fun s => (ρ s).bind (g s) := fun D hD =>
  (Negl.ex ρ (ε := fun s a => |(f s a).pr (D s · = 1) - (g s a).pr (D s · = 1)|)
      fun a ha => h a ha D hD).mono fun s => by
    rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub]
    exact Law.abs_ex_le _ _

/-- An independent draw can be fixed to a value that avoids a negligible event. -/
theorem bind_of_good (ρ : ∀ s, Law (A s)) {f g : ∀ s, A s → Law (X s)} (good : ∀ s, A s → Prop)
    (rare : Negl fun s => (ρ s).pr (¬good s ·))
    (h : ∀ a : ∀ s, A s, (∀ s, a s ∈ (ρ s).support) → (∀ᶠ s in atTop, good s (a s)) →
      (fun s => f s (a s)) ≋ fun s => g s (a s)) :
    (fun s => (ρ s).bind (f s)) ≋ fun s => (ρ s).bind (g s) := by
  have near (f : ∀ s, A s → Law (X s)) : (fun s => (ρ s).bind (f s)) ≋ fun s => ((ρ s).cond (good s)).bind (f s) :=
    of_close rare (.of_forall fun s => (close_cond _ _).bind_left _)
  refine (near f).trans (.trans (bind _ fun a ha => h a (fun s => Law.support_cond_subset _ _ (ha s)) ?_) (near g).symm)
  filter_upwards [rare.le_const (c := 1 / 2) (by norm_num)] with s rare
  rw [Law.pr_not] at rare
  exact ((Law.mem_support_cond (by linarith)).1 (ha s)).2

/-- Two maps that differ only with negligible probability. -/
theorem map_map (ρ : ∀ s, Law (A s)) {f g : ∀ s, A s → X s} (rare : Negl fun s => (ρ s).pr fun a => f s a ≠ g s a) :
    (fun s => (ρ s).map (f s)) ≋ fun s => (ρ s).map (g s) :=
  of_close rare (.of_forall fun _ => close_map_map _ _ _)

variable [∀ s, Fintype (J s)] [hJ : Few J]

/-- Independent samples. -/
theorem pi {μ ν : ∀ s, J s → Law (X s)} (h : ∀ j : ∀ s, J s, (fun s => μ s (j s)) ≋ fun s => ν s (j s)) :
    (fun s => Law.pi (μ s)) ≋ fun s => Law.pi (ν s) := by
  have := hJ.nonempty
  refine of_indist (Few.card J) fun S hS pos => ?_
  filter_upwards [eventually_forall_of_choices' (P := fun s j => μ s j ≈[S s, 1 / S s] ν s j)
    fun j => (h j).indist hS (.of_forall pos)] with s h
  exact (Indist.pi h).mono le_rfl (by simp [div_eq_mul_inv])

/-- A hybrid argument that removes the elements of `J` one at a time, those of least rank first. -/
theorem hybrid [∀ s, DecidableEq (J s)] (rank : ∀ s, J s → ℕ) (H : ∀ s, Finset (J s) → Law (X s))
    (step : ∀ (j : ∀ s, J s) (U : ∀ s, Finset (J s)), (∀ s, j s ∉ U s) → (∀ s, ∀ i ∈ U s, rank s (j s) ≤ rank s i) →
      (fun s => H s (insert (j s) (U s))) ≋ fun s => H s (U s)) :
    (fun s => H s Finset.univ) ≋ fun s => H s ∅ := by
  refine of_indist (Few.card J) fun S hS pos => ?_
  filter_upwards [eventually_forall_of_choices (A := fun s => J s × Finset (J s))
    (Q := fun s p => p.1 ∉ p.2 ∧ ∀ i ∈ p.2, rank s p.1 ≤ rank s i)
    (P := fun s p => H s (insert p.1 p.2) ≈[S s, 1 / S s] H s p.2)
    (fun s => ⟨((hJ.nonempty s).some, ∅), by simp⟩)
    fun p hp => (step _ _ (fun s => (hp s).1) fun s => (hp s).2).indist hS (.of_forall pos)] with s h
  have le (j : J s) : rank s j ≤ Finset.univ.sup (rank s) := Finset.le_sup (Finset.mem_univ j)
  refine (Indist.chain_insert (fun j => Finset.univ.sup (rank s) - rank s j) (e := fun _ => 1 / S s)
    (fun j U hj hU => h (j, U) ⟨hj, fun i hi => ?_⟩) Finset.univ).mono le_rfl (by simp [div_eq_mul_inv])
  have := hU i hi
  have := le j
  dsimp only
  omega

end Alike

/-! ## Dense laws -/

/-- `ν` is at most a feasible multiple of `μ`. This holds if `ν` is `μ` conditioned on an event of probability
`2 ^ (-O(s))`. -/
def DenseIn (ν μ : ∀ s, Law (A s)) : Prop :=
  ∃ C, Feasible C ∧ ∀ᶠ s in atTop, ∀ φ : A s → ℝ, (∀ a, 0 ≤ φ a) → (ν s).ex φ ≤ C s * (μ s).ex φ

namespace DenseIn
variable {μ ν π : ∀ s, Law (A s)}

theorem refl (μ : ∀ s, Law (A s)) : DenseIn μ μ := ⟨_, .const 1, .of_forall fun _ _ _ => by simp⟩

theorem trans (h : DenseIn π ν) (h' : DenseIn ν μ) : DenseIn π μ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨_, hC.mul hC', ?_⟩
  filter_upwards [h, h'] with s h h' φ hφ
  rw [Nat.cast_mul, mul_assoc]
  exact (h φ hφ).trans (mul_le_mul_of_nonneg_left (h' φ hφ) (Nat.cast_nonneg _))

theorem of_mass_le (C : ℕ) (h : ∀ s a, (ν s).mass a ≤ C * (μ s).mass a) : DenseIn ν μ :=
  ⟨_, .const C, .of_forall fun s _ hφ => Law.ex_le_mul_ex_of_mass_le (h s) hφ⟩

theorem bind (h : DenseIn ν μ) (f : ∀ s, A s → Law (J s)) :
    DenseIn (fun s => (ν s).bind (f s)) fun s => (μ s).bind (f s) :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun s h φ hφ => h (fun a => (f s a).ex φ) fun _ => Law.ex_nonneg _ φ hφ⟩

theorem cond {E : ∀ s, A s → Prop} {C : ℕ → ℕ} (hC : Feasible C) (likely : ∀ᶠ s in atTop, 1 ≤ C s * (μ s).pr (E s)) :
    DenseIn (fun s => (μ s).cond (E s)) μ := by
  classical
  refine ⟨C, hC, likely.mono fun s likely φ hφ => ?_⟩
  refine (le_mul_of_one_le_left (Law.ex_nonneg _ φ hφ) likely).trans ?_
  rw [mul_assoc, Law.pr_mul_ex_cond]
  exact mul_le_mul_of_nonneg_left (Law.ex_mono _ fun a => by split_ifs; exacts [le_rfl, hφ a]) (Nat.cast_nonneg _)

theorem negl_ex (h : DenseIn ν μ) {φ : ∀ s, A s → ℝ} (nonneg : ∀ s a, 0 ≤ φ s a) (hφ : Negl fun s => (μ s).ex (φ s)) :
    Negl fun s => (ν s).ex (φ s) :=
  let ⟨_, hC, h⟩ := h
  (hφ.feasible_mul hC).of_le (h.mono fun s h => h _ (nonneg s))

theorem negl_pr (h : DenseIn ν μ) {E : ∀ s, A s → Prop} (hE : Negl fun s => (μ s).pr (E s)) :
    Negl fun s => (ν s).pr (E s) :=
  h.negl_ex (fun _ _ => by split_ifs <;> norm_num) hE

end DenseIn

/-! ## Search problems -/

/-- For `(x, y)` drawn from `μ`, circuits of feasible size find `y` from `x` only with negligible probability. -/
def Hard (μ : ∀ s, Law (X s × Y s)) : Prop :=
  ∀ F : ∀ s, X s → Y s, Easy F → Negl fun s => (μ s).pr fun p => F s p.1 = p.2

namespace Hard
variable {μ ν : ∀ s, Law (X s × Y s)}

theorem unpredictable (h : Hard μ) {S : ℕ → ℕ} (hS : Feasible S) (pos : ∀ᶠ s in atTop, 0 < S s) :
    ∀ᶠ s in atTop, Unpredictable (μ s) (S s) (1 / S s) :=
  have (s : ℕ) : Nonempty (Y s) := (μ s).nonempty.map Prod.snd
  eventually_forall_circuits (ε := fun s F => (μ s).pr fun p => F p.1 = p.2) h hS pos

theorem congr (h : Hard μ) (e : ∀ s, ν s = μ s) : Hard ν := by rwa [funext e]

theorem of_dense (h : Hard μ) (dense : DenseIn ν μ) : Hard ν := fun F hF => dense.negl_pr (h F hF)

/-- Success can be recognized from the problem together with its answer. -/
theorem of_alike [∀ s, Faithful (Y s)] [Short Y] (h : Hard μ) (alike : μ ≋ ν) : Hard ν := fun F hF => by
  classical
  have test : Easy fun s (p : Y s × Y s) => if p.1 = p.2 then (1 : F2) else 0 :=
    .of_circ (fun s => (IsProj.id.fst.hasCirc (s := 0)).eqTest (IsProj.id.snd.hasCirc (s := 0))) (by feasible)
  refine ((h F hF).add (alike _ (test.comp ((hF.comp Easy.id.fst).prodMk Easy.id.snd)))).mono fun s => ?_
  have same (π : Law (X s × Y s)) :
      (π.pr fun p => (if F s p.1 = p.2 then (1 : F2) else 0) = 1) = π.pr fun p => F s p.1 = p.2 :=
    π.pr_congr fun p => by split_ifs with e <;> simp [e]
  dsimp only
  rw [same, same, abs_sub_comm]
  linarith [le_abs_self (((ν s).pr fun p => F s p.1 = p.2) - (μ s).pr fun p => F s p.1 = p.2)]

/-- A reduction with coins `a`. It poses the problem `pose a x`, and reads the old answer from the new one. -/
theorem reduce {π : ∀ s, Law (J s)} {x : ∀ s, J s → X s} {y : ∀ s, J s → Y s}
    (h : Hard fun s => (π s).map fun ω => (x s ω, y s ω)) (ρ : ∀ s, Law (A s)) (pose : ∀ s, A s → X s → X' s)
    (answer : ∀ s, A s → J s → Y' s) (read : ∀ s, A s → X s × Y' s → Y s)
    (easy_pose : ∀ a : ∀ s, A s, Easy fun s => pose s (a s)) (easy_read : ∀ a : ∀ s, A s, Easy fun s => read s (a s))
    (correct : ∀ᶠ s in atTop, ∀ a ∈ (ρ s).support, ∀ ω ∈ (π s).support, read s a (x s ω, answer s a ω) = y s ω) :
    Hard fun s => (ρ s).bind fun a => (π s).map fun ω => (pose s a (x s ω), answer s a ω) := fun F hF => by
  simp only [Law.pr_bind, Law.pr_map]
  refine Negl.ex ρ fun a ha => (h _ ((easy_read a).comp (Easy.id.prodMk (hF.comp (easy_pose a))))).of_le ?_
  filter_upwards [correct] with s correct
  rw [Law.pr_map]
  exact Law.pr_mono_support _ fun ω hω found => by dsimp only; rw [found, correct _ (ha s) ω hω]

/-- A hint with feasibly many values can be guessed. -/
theorem hint {Ω P : ℕ → Type} [∀ s, Fintype (P s)] [hP : Few P] {μ : ∀ s, Law (Ω s)} {x : ∀ s, Ω s → X s}
    {y : ∀ s, Ω s → Y s} (h : Hard fun s => (μ s).map fun ω => (x s ω, y s ω)) (p : ∀ s, Ω s → P s)
    (hint : ∀ s, P s → X' s) : Hard fun s => (μ s).map fun ω => ((x s ω, hint s (p s ω)), y s ω) := fun F hF => by
  have := hP.nonempty
  have mean : Negl fun s => (unif (P s)).ex fun v => (μ s).pr fun ω => F s (x s ω, hint s v) = y s ω :=
    .ex _ fun v _ => by simpa only [Law.pr_map] using h _ (hF.comp (Easy.id.prodMk (.const fun s => hint s (v s))))
  refine (mean.feasible_mul (Few.card P)).mono fun s => ?_
  rw [← sum_eq_card_mul_ex_unif, Law.pr_map]
  exact le_trans (Law.pr_mono _ fun ω found => ⟨p s ω, found⟩) (Law.pr_exists_le _ _)

end Hard

end CipherToDecoding
