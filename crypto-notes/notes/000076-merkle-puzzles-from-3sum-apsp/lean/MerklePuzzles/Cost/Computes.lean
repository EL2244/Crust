import MerklePuzzles.Cost.Uniform

/-!
# Functions that are computed wherever the attack succeeds

An attacker may succeed at some lengths only. An algorithm that calls the attacker has its cost at every length, and is
correct at the large lengths of that kind, which form the filter `good`. Since its error is negligible, it can be called
polynomially often as if it were exact.
-/

noncomputable section
namespace MerklePuzzles
open Filter

variable [Scale] [Model] {J X Y Z Ω : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)]
  {a b c s t : ℝ} {good : Filter ℕ}

/-- A randomized algorithm of cost `n ^ (a + o(1))` computes `f` with negligible error at the `good` lengths. -/
structure Computes (good : Filter ℕ) (a : ℝ) (f : ∀ N, X N → Y N) : Prop where
  algorithm : ∃ (A : ∀ N, X N → Law (Y N)) (ε : ℕ → ℝ), Samples a A ∧ Negligible ε ∧
    ∀ᶠ N in good, ∀ x, (A N x).pr (· ≠ f N x) ≤ ε N

variable {f : ∀ N, X N → Y N}

theorem Fast.computes (h : Fast a f) : Computes good a f :=
  ⟨_, _, h.samples, .zero, .of_forall fun N x => by classical simp [Law.pr_pure]⟩

namespace Computes

theorem input : Computes good a f → Sized X a | ⟨_, _, h, _⟩ => h.input

theorem output : Computes good a f → Sized Y a | ⟨_, _, h, _⟩ => h.output

theorem mono (h : Computes good a f) (le : a ≤ b := by exponents) : Computes good b f :=
  let ⟨A, ε, samples, rest⟩ := h
  ⟨A, ε, samples.mono le, rest⟩

theorem of_eventually_eq {g : ∀ N, X N → Y N} (h : Computes good a f) (eq : ∀ᶠ N in good, ∀ x, f N x = g N x) :
    Computes good a g :=
  let ⟨A, ε, samples, small, correct⟩ := h
  ⟨A, ε, samples, small, by filter_upwards [correct, eq] with N correct eq x using eq x ▸ correct x⟩

theorem of_eq {g : ∀ N, X N → Y N} (h : Computes good a f) (eq : ∀ N x, f N x = g N x) : Computes good a g :=
  h.of_eventually_eq (.of_forall eq)

/-- Compute `f`, and go on with the input and the result. -/
protected theorem bind {g : ∀ N, X N × Y N → Z N} :
    Computes good a f → Computes good a g → Computes good a fun N x => g N (x, f N x)
  | ⟨A, ε, samples, small, correct⟩, ⟨B, δ, samples', small', correct'⟩ => by
    refine ⟨_, _, samples.bind (k := fun N x y => B N (x, y)) samples', small'.add small, ?_⟩
    filter_upwards [correct, correct'] with N correct correct' x
    have := (A N x).ex_le_add_pr (φ := fun y => (B N (x, y)).pr (· ≠ g N (x, f N x))) (bad := (· ≠ f N x))
      ((Law.pr_nonneg ..).trans (correct' (x, f N x))) (fun _ => Law.pr_le_one ..)
      fun y eq => by rw [not_not.1 eq]; exact correct' _
    exact this.trans (add_le_add le_rfl (correct x))

theorem comp {g : ∀ N, Y N → Z N} (hg : Computes good a g) (hf : Computes good a f) :
    Computes good a fun N x => g N (f N x) :=
  let ⟨_, ε, samples, small, correct⟩ := hg
  hf.bind (g := fun N p => g N p.2)
    ⟨_, ε, samples.comp (Local.id.snd.fast (hf.input.prod hf.output) hf.output), small, correct.mono fun _ h p => h p.2⟩

/-- Follow `f` by a local step, which sees both the input and the result. -/
theorem step (hf : Computes good a f) (g : ∀ N, X N → Y N → Z N) [hZ : Sized Z t]
    (h : Local fun N (p : X N × Y N) => g N p.1 p.2 := by locality) (le : t ≤ a := by exponents) :
    Computes good a fun N x => g N x (f N x) :=
  hf.bind (h.fast (hf.input.prod hf.output) (hZ.mono le)).computes

/-- A reduction may draw a uniform element, and be wrong with negligible probability. -/
theorem of_random [∀ N, Stored (Ω N)] [∀ N, Finite (Ω N)] [∀ N, Nonempty (Ω N)] [Drawable Ω t] [Sized X s]
    {g : ∀ N, X N × Ω N → Y N} {δ : ℕ → ℝ} (h : Computes good a g) (small : Negligible δ)
    (likely : ∀ᶠ N in good, ∀ x, ((unif (Ω N)).pr fun ω => g N (x, ω) ≠ f N x) ≤ δ N)
    (le : max s t ≤ a := by exponents) : Computes good a f := by
  obtain ⟨A, ε, samples, small', correct⟩ := h
  refine ⟨_, _, Samples.draw (k := fun N x ω => A N (x, ω)) samples le, small'.add small, ?_⟩
  filter_upwards [correct, likely] with N correct likely x
  have := (unif (Ω N)).ex_le_add_pr (φ := fun ω => (A N (x, ω)).pr (· ≠ f N x)) (bad := fun ω => g N (x, ω) ≠ f N x)
    ((Law.pr_nonneg ..).trans (correct (x, Classical.arbitrary _))) (fun _ => Law.pr_le_one ..)
    fun ω eq => by rw [← not_not.1 eq]; exact correct _
  exact this.trans (add_le_add le_rfl (likely x))

/-- Call `g` on every entry of a table. -/
theorem each [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [j : Count J c] {u : ∀ N, X N → J N → Y N}
    {g : ∀ N, Y N → Z N} (hu : Fast a u) (h : Computes good b g) (le : c + b ≤ a := by exponents) :
    Computes good a fun N x j => g N (u N x j) := by
  have (N : ℕ) : Fintype (J N) := Fintype.ofEquiv _ number.symm
  obtain ⟨A, ε, samples, small, correct⟩ := h
  refine ⟨_, _, samples.each hu le, small.mul j.grows.poly, correct.mono fun N correct x => ?_⟩
  rw [← card_eq_count]
  refine (Law.pr_mono _ (E' := fun z : J N → Z N => ∃ j, z j ≠ g N (u N x j))
    fun z ne => not_forall.1 fun eq => ne (funext eq)).trans (Law.pr_exists_le_card_mul_const _ fun j => ?_)
  classical
  have := correct (u N x j)
  rwa [Law.pr_eq, ← Law.ex_pi_apply (fun j => A N (u N x j)) j, ← Law.pr_eq] at this

/-- A loop of `n ^ o(1)` rounds. All rounds use the same coins, since the correct states do not depend on them. -/
theorem loop (T : ℕ → ℕ) [Param T] [Small T] [Short Y] (state : ∀ N, X N → ℕ → Y N)
    {next : ∀ N, X N × ℕ × Y N → Y N} (start : Fast a fun N x => state N x 0) (h : Computes good a next)
    (spec : ∀ N x, ∀ t < T N, next N (x, t, state N x t) = state N x (t + 1)) :
    Computes good a fun N x => state N x (T N) := by
  obtain ⟨A, ε, ⟨⟨r, g, δ, param, grows, fast, small', close⟩, input⟩, small, correct⟩ := h
  have sized := start.input.prod (Sized.coins r)
  let run (N : ℕ) (p : X N × (Fin (r N) → Bool)) (t : ℕ) : Y N :=
    Nat.rec (state N p.1 0) (fun t y => g N ((p.1, t, y), p.2)) t
  have all := Fast.loop T run (next := fun N p => g N ((p.1.1, p.2), p.1.2))
    (start.comp (Local.id.fst.fast sized start.input))
    (fast.comp (Local.fast (by locality) (sized.prod (.prod (.infer start.nonneg) start.output)) fast.input))
    fun _ _ _ _ => rfl
  refine ⟨fun N x => law fun coins => run N (x, coins) (T N), _,
    ⟨⟨r, _, _, param, grows, all, .zero, fun _ _ => .refl _⟩, start.input⟩, (small.add small').mul (.infer T),
    correct.mono fun N correct x => ?_⟩
  have union := (unif (Fin (r N) → Bool)).pr_exists_le_card_mul_const (p := ε N + δ N)
    (E := fun (t : Fin (T N)) coins => g N ((x, t, state N x t), coins) ≠ next N (x, t, state N x t))
    fun t => ((close N _).symm.pr_le (· ≠ next N (x, t, state N x t))).trans (add_le_add (correct _) le_rfl)
  rw [Fintype.card_fin] at union
  refine le_trans (Law.pr_mono (unif _) (E := fun coins => run N (x, coins) (T N) ≠ state N x (T N))
    fun coins wrong => not_forall.1 fun right => wrong ?_) union
  suffices ∀ t ≤ T N, run N (x, coins) t = state N x t from this _ le_rfl
  intro t le
  induction t with
  | zero => rfl
  | succ t ih =>
    show g N ((x, t, run N (x, coins) t), coins) = _
    rw [ih (by omega), right ⟨t, le⟩, spec N x t le]

end Computes

end MerklePuzzles
