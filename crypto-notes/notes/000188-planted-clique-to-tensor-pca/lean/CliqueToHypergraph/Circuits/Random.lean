import CliqueToHypergraph.Circuits.Easy

/-!
# Random circuits

A randomized algorithm is a probability distribution over circuits. Its coins are fixed at the end, so whatever depends
only on them costs nothing, and they may have any real probabilities.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {X Y Y' ι : Type} [Bits X] [Bits Y] [Bits Y'] [Fintype ι] {s t : ℕ}

/-- Some random circuit, in which each output bit costs at most `s` gates, has the output law `K x` on every input
`x`. -/
def RandomCirc (s : ℕ) (K : X → Law Y) : Prop :=
  ∃ C : Law (X → Y), (∀ f ∈ C.support, LocalCirc f s) ∧ ∀ x, K x = C.map fun f => f x

/-- A monotone function on finitely many points is the distribution function of a random threshold. -/
theorem exists_random_threshold (V : Finset ℝ) {g : ℝ → ℝ} (mono : Monotone g) (range : ∀ v ∈ V, 0 ≤ g v ∧ g v ≤ 1) :
    ∃ μ : Law ℝ, ∀ v ∈ V, μ.pr (· ≤ v) = g v := by
  classical
  induction V using Finset.strongInduction generalizing g with | H V ih => ?_
  obtain rfl | ne := V.eq_empty_or_nonempty
  · exact ⟨Law.pure 0, by simp⟩
  obtain ⟨a, ha, top⟩ := exists_max_image V id ne
  obtain ⟨h0, h1⟩ := range a ha
  obtain ⟨μ, hμ⟩ := ih (V.erase a) (erase_ssubset ha) (g := fun v => g v / g a)
    (fun _ _ h => div_le_div_of_nonneg_right (mono h) h0) fun v hv =>
    ⟨div_nonneg (range v (mem_of_mem_erase hv)).1 h0, div_le_one_of_le₀ (mono (top v (mem_of_mem_erase hv))) h0⟩
  refine ⟨(coin (g a)).bind fun b => if b then μ.map (min · a) else Law.pure (a + 1), fun v hv => ?_⟩
  have le : v ≤ a := top v hv
  have far : ¬ a + 1 ≤ v := by linarith
  simp only [Law.pr_bind, ex_coin h0 h1, ite_true, Bool.false_eq_true, ite_false, Law.pr_map, Law.pr_pure, far, mul_zero,
    add_zero]
  obtain rfl | lt := le.eq_or_lt
  · rw [μ.pr_eq_one fun _ => min_le_right _ _, mul_one]
  rw [μ.pr_congr (F := (· ≤ v)) fun _ => by simp [lt.not_ge], hμ v (mem_erase.2 ⟨lt.ne, hv⟩)]
  obtain zero | pos := h0.eq_or_lt
  · rw [← zero, zero_mul]; exact le_antisymm (range v hv).1 (zero ▸ mono le)
  · field_simp

namespace RandomCirc

variable {K K' : X → Law Y}

theorem mono (h : RandomCirc s K) (le : s ≤ t) : RandomCirc t K :=
  let ⟨C, small, e⟩ := h
  ⟨C, fun f hf => (small f hf).mono le, e⟩

theorem congr (h : RandomCirc s K) (e : ∀ x, K' x = K x) : RandomCirc s K' := (funext e : K' = K) ▸ h

theorem pure {f : X → Y} (h : LocalCirc f s) : RandomCirc s fun x => Law.pure (f x) :=
  ⟨Law.pure f, by simpa [Law.support_pure] using h, fun _ => rfl⟩

/-- Coins of any kind are free. -/
theorem mix_support {Ω : Type*} (μ : Law Ω) {K : Ω → X → Law Y} (h : ∀ ω ∈ μ.support, RandomCirc s (K ω)) :
    RandomCirc s fun x => μ.bind fun ω => K ω x := by
  have : Nonempty (Law (X → Y)) := let ⟨ω, hω⟩ := μ.support_nonempty; ⟨(h ω hω).choose⟩
  choose! C small e using h
  refine ⟨μ.bind C, fun f hf => ?_, fun x => (μ.bind_congr_support fun ω hω => e ω hω x).trans (μ.bind_map _ _).symm⟩
  obtain ⟨ω, hω, hf⟩ := Law.mem_support_bind.1 hf
  exact small ω hω f hf

theorem mix {Ω : Type*} (μ : Law Ω) {K : Ω → X → Law Y} (h : ∀ ω, RandomCirc s (K ω)) :
    RandomCirc s fun x => μ.bind fun ω => K ω x :=
  mix_support μ fun ω _ => h ω

theorem coins {Ω : Type*} (μ : Law Ω) {f : Ω → X → Y} (h : ∀ ω, LocalCirc (f ω) s) :
    RandomCirc s fun x => μ.map fun ω => f ω x :=
  mix μ fun ω => pure (h ω)

theorem const (μ : Law Y) : RandomCirc 0 fun _ : X => μ :=
  (coins μ fun y => (IsProj.const y).localCirc).congr fun _ => μ.map_id.symm

theorem bind {L : X → Y → Law Y'} (hK : RandomCirc s K) (hL : RandomCirc t fun z : X × Y => L z.1 z.2) :
    RandomCirc ((2 * t + 1) * (s + 1)) fun x => (K x).bind (L x) := by
  obtain ⟨C, small, e⟩ := hK
  obtain ⟨D, small', e'⟩ := hL
  refine (mix_support C fun f hf => mix_support D fun g hg =>
    pure (localCirc_call (small' g hg) (IsProj.id.localCirc.prodMk (small f hf)))).congr fun x => ?_
  rw [e, Law.map_bind]
  exact C.bind_congr fun f => e' (x, f x)

theorem map {f : X → Y → Y'} (hK : RandomCirc s K) (hf : LocalCirc (fun z : X × Y => f z.1 z.2) t) :
    RandomCirc ((2 * t + 1) * (s + 1)) fun x => (K x).map (f x) :=
  hK.bind (pure hf)

theorem call {K : Y → Law Y'} (hK : RandomCirc s K) {f : X → Y} (hf : LocalCirc f t) :
    RandomCirc ((2 * s + 1) * (t + 1)) fun x => K (f x) :=
  let ⟨C, small, e⟩ := hK
  (mix_support C fun g hg => pure (localCirc_call (small g hg) hf)).congr fun _ => e _

theorem pi {K : ι → X → Law Y} (h : ∀ i, RandomCirc s (K i)) : RandomCirc s fun x => Law.pi fun i => K i x := by
  choose C small e using h
  refine (mix_support (Law.pi C) fun f hf =>
    pure (f := fun x i => f i x) (.pi fun i => small i _ (Law.mem_support_pi.1 hf i))).congr fun x => ?_
  simp only [e]
  exact Law.pi_map C fun _ f => f x

/-- A coin whose probability is any monotone function of an easy number: compare with a random threshold. -/
theorem coin_monotone {g : ℝ → ℝ} (mono : Monotone g) {f : X → ℝ} (h : EasyReal s f) :
    RandomCirc (17 * (s + 3) ^ 4 + 1) fun x => coin (g (f x)) := by
  obtain ⟨V, hV⟩ := h.finite_range
  obtain ⟨μ, hμ⟩ := exists_random_threshold V (g := fun v => max 0 (min 1 (g v)))
    (fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (mono h)))
    fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine (coins μ fun θ => ((EasyReal.const θ).le h).localCirc).congr fun x => ?_
  simp only [Law.map_eq_coin, decide_eq_true_eq, hμ _ (hV x), ← coin_eq_clamp]

theorem coin {f : X → ℝ} (h : EasyReal s f) : RandomCirc (17 * (s + 3) ^ 4 + 1) fun x => coin (f x) :=
  coin_monotone monotone_id h

theorem randomSign {f : X → ℝ} (h : EasyReal s f) : RandomCirc (17 * (s + 3) ^ 4 + 1) fun x => randomSign (f x) :=
  coin_monotone (g := fun m => (1 + m) / 2) (fun _ _ h => by dsimp only; linarith) h

theorem signs {m : X → ι → ℝ} (h : ∀ i, RandomCirc s fun x => CliqueToHypergraph.randomSign (m x i)) :
    RandomCirc s fun x => signs (m x) :=
  pi h

/-- Fixing the coins: one of the circuits does as well as the random one, for any payoff. -/
theorem exists_circuit {Ω : Type*} (h : RandomCirc s K) (μ : Law Ω) (input : Ω → X) (payoff : Ω → Y → ℝ) :
    ∃ f : X → Y, LocalCirc f s ∧
      (μ.ex fun ω => (K (input ω)).ex (payoff ω)) ≤ μ.ex fun ω => payoff ω (f (input ω)) := by
  obtain ⟨C, small, e⟩ := h
  obtain ⟨f, hf, good⟩ := C.exists_mem_ex_le fun f => μ.ex fun ω => payoff ω (f (input ω))
  exact ⟨f, small f hf, by simpa only [e, Law.ex_map, μ.ex_comm C] using good⟩

end RandomCirc

/-- A small random circuit tosses a sign of mean `f x`. Unlike the easy functions, these may be averages of
exponentially many terms. -/
structure Tossable (s : ℕ) (f : X → ℝ) : Prop where
  bounded : ∀ x, |f x| ≤ 1
  toss : RandomCirc s fun x => randomSign (f x)

theorem RandomCirc.tossable {K : X → Law Bool} (h : RandomCirc s K) : Tossable s fun x => (K x).ex sgn :=
  ⟨fun _ => Law.abs_ex_le_const _ fun b => (abs_sgn b).le, h.congr fun _ => randomSign_ex_sgn _⟩

theorem EasyReal.tossable {f : X → ℝ} (h : EasyReal s f) (bounded : ∀ x, |f x| ≤ 1) :
    Tossable (17 * (s + 3) ^ 4 + 1) f :=
  ⟨bounded, .randomSign h⟩

namespace Tossable

variable {f g : X → ℝ}

theorem mono (h : Tossable s f) (le : s ≤ t) : Tossable t f := ⟨h.bounded, h.toss.mono le⟩

theorem congr (h : Tossable s f) (e : ∀ x, g x = f x) : Tossable s g := (funext e : g = f) ▸ h

theorem ex_sgn (h : Tossable s f) (x : X) : (randomSign (f x)).ex sgn = f x := by
  rw [ex_randomSign_sgn, clip_of_abs_le (h.bounded x)]

theorem call {g : Y → ℝ} (hg : Tossable s g) {f : X → Y} (hf : LocalCirc f t) :
    Tossable ((2 * s + 1) * (t + 1)) fun x => g (f x) :=
  ⟨fun _ => hg.bounded _, hg.toss.call hf⟩

theorem mix {Ω : Type*} (μ : Law Ω) {f : Ω → X → ℝ} (h : ∀ ω, Tossable s (f ω)) :
    Tossable s fun x => μ.ex fun ω => f ω x :=
  (RandomCirc.mix μ fun ω => (h ω).toss).tossable.congr fun x => μ.ex_congr fun ω => ((h ω).ex_sgn x).symm

theorem ex {K : X → Law Y} {f : X → Y → ℝ} (hK : RandomCirc s K) (hf : Tossable t fun z : X × Y => f z.1 z.2) :
    Tossable ((2 * t + 1) * (s + 1)) fun x => (K x).ex (f x) :=
  (hK.bind (L := fun x y => randomSign (f x y)) hf.toss).tossable.congr fun x =>
    (K x).ex_congr fun y => (hf.ex_sgn (x, y)).symm

theorem sgn {b : X → Bool} (h : LocalCirc b s) : Tossable s fun x => sgn (b x) := (RandomCirc.pure h).tossable

theorem mul (hf : Tossable s f) (hg : Tossable t g) : Tossable (s + t + 1) fun x => f x * g x := by
  obtain ⟨C, small, e⟩ := hf.toss
  obtain ⟨D, small', e'⟩ := hg.toss
  refine (RandomCirc.mix_support C fun c hc => .mix_support D fun d hd =>
    .pure (localCirc_op (· == ·) (small c hc) (small' d hd))).tossable.congr fun x => ?_
  rw [← hf.ex_sgn x, ← hg.ex_sgn x]
  simp only [e, e', Law.ex_map, Law.ex_bind, Law.ex_pure, sgn_beq, Law.ex_const_mul, Law.ex_mul_const]

end Tossable

end CliqueToHypergraph
