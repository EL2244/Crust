import Validator.Statement
import Validator.Planted.ExampleChains
/-! Deliberately faulty validators that satisfy Supply, because in the game they never or almost never accept. They show why
the real validator's code must also be tested and read. W is any validator with Few (its bases, pass, keep are kept). -/
open Finset Classical
namespace ByteValidator.PlantedCases
theorem mean_le {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem Pr_nn {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ Pr E :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
theorem Pr_mono {Ω : Type} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ x, E x → E' x) : Pr E ≤ Pr E' :=
  mean_le fun x => by
    by_cases a : E x
    · simp [a, h x a]
    · simp only [a, if_false]; split <;> norm_num
/-- A uniform variable that can be moved to any other value by a bijection takes one value with chance at most 1 / card. -/
theorem Pr_sym {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] (f : Ω → B) (k : B) (h : ∀ b, ∃ e : Ω → Ω, e.Injective ∧ ∀ x, f x = k → f (e x) = b) :
    Pr (f · = k) ≤ 1 / Fintype.card B := by
  have c : Fintype.card B * #{x | f x = k} ≤ Fintype.card Ω := by
    rw [← card_univ (α := Ω), card_eq_sum_card_fiberwise (s := univ) (f := f) (t := univ) (by simp)]
    refine le_trans (by simp) (sum_le_sum (f := fun _ : B => #{x | f x = k}) fun b _ => ?_)
    obtain ⟨e, i, m⟩ := h b
    exact card_le_card_of_injOn e (fun x hx => by simpa using m x (by simpa using hx)) i.injOn
  haveI : Nonempty B := ⟨k⟩
  have p : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have q : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rw [Pr, mean, sum_boole, div_le_div_iff₀ p q, one_mul, mul_comm]
  exact_mod_cast c
instance : Nonempty Ans := ⟨fun _ => ⟨zero 64, rfl⟩⟩
theorem chance_mono (V c files A T N) {E E' : Game V → Tape T → (Fin N → Tape T) → Prop} (h : ∀ Γ ω τ, E Γ ω τ → E' Γ ω τ) :
    chance V c files A T N E ≤ chance V c files A T N E' := Pr_mono fun _ => h _ _ _
theorem arith {T N : ℕ} {b s w : ℝ} (h : b ≤ T / 2 ^ 130 + 1 / 2 ^ 120) (s0 : 0 ≤ s) (w0 : 0 ≤ w) :
    b ≤ T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * N) + s + w := by
  have : (0 : ℝ) ≤ 32 * (T + 1) ^ 2 / 2 ^ 256 := by positivity
  have : (0 : ℝ) ≤ T / (4 * N) := by positivity
  linarith
/-- When t holds it accepts every list of blocks that parses and is covered by subsidy: no name test, no proof test. -/
noncomputable def guard (W : Validator) (t : Cfg → Coin → Log → Bool) : Validator :=
  {W with run := fun c _ r g bs => if t c r g ∧ ∃ ch ∈ parse c bs, Cov c bs ch then some ⟨[], []⟩ else none}
theorem guard_supply (W : Validator) (t) (a : Apart) (f : Few W) (h : ∀ c files A T N,
    chance (guard W t) c files A T N (fun Γ ω _ => t Γ.c Γ.r (Γ.G ω T) = true) ≤ T / 2 ^ 130 + 1 / 2 ^ 120) : Supply (guard W t) := by
  refine ⟨a, f, ?_, fun c f r g bs m => by_contra fun n => m (if_neg fun x => n x.2), fun c files A T N _ => ⟨?_, ?_⟩⟩
  · intro c f r g bs R m
    simp only [guard, Option.mem_def] at m
    split at m <;> cases m
    simp
  · refine (mean_le (g := fun _ => 0) fun x => (sum_eq_zero fun j _ => ?_).le).trans (by rw [mean, sum_const_zero, zero_div]; positivity)
    rw [Nat.cast_eq_zero, Game.reads]
    refine Nat.sInf_eq_zero.mpr (.inl (.inl ?_))
    rintro p ⟨-, -, -, o, ⟨⟨R, m, i⟩, -⟩, -⟩
    simp only [Game.report, guard, Option.mem_def] at m
    split at m
    · cases m; cases i
    · cases m
  · have := (chance_mono (guard W t) c files A T N (E := fun Γ ω _ => Γ.Broken ω) fun Γ ω _ b => by
      have := b.1
      simp only [Game.report, guard] at this
      exact by_contra fun n => this (if_neg fun x => n x.1)).trans (h c files A T N)
    rw [broken]
    have s : 0 ≤ short (guard W t) c files A T N := Pr_nn _
    have w : 0 ≤ wide (guard W t) c files A T N := Pr_nn _
    exact arith this s w
theorem none_supply (W : Validator) (a : Apart) (f : Few W) : Supply (guard W fun _ _ _ => false) :=
  guard_supply W _ a f fun _ _ _ _ _ => (mean_le (g := fun _ => 0) fun x => by simp).trans (by rw [mean, sum_const_zero, zero_div]; positivity)
/-- Accept if the first coin is k: what a fixed seed supplies. -/
theorem coin_supply (W : Validator) (a : Apart) (f : Few W) (k : F) : Supply (guard W fun _ r _ => r 0 = k) :=
  guard_supply W _ a f fun c files A T N => by
    have := Pr_sym (fun x : Coin × Tape T × (Fin N → Tape T) => x.1 0) k fun b =>
      ⟨fun x => (fun i => Equiv.swap k b (x.1 i), x.2), fun x y e => by
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (funext fun i => (Equiv.swap k b).injective (congrFun e.1 i)) e.2, fun x e => by simp [show x.1 0 = k from e]⟩
    rw [F.card] at this
    refine (Pr_mono fun x h => by simpa using h).trans (this.trans ?_)
    have : (0 : ℝ) ≤ T / 2 ^ 130 := by positivity
    refine le_trans ?_ (le_add_of_nonneg_left this)
    norm_num
theorem G_src {V} (Γ : Game V) {T} (ω : Tape T) {p a} : ∀ {n}, Γ.G ω n p = some a → ∃ j, ω j = a
  | 0, h => by cases h
  | n + 1, h => by
    rw [Game.G, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact G_src Γ ω h
    · split at h
      · exact List.mem_ofFn.mp (List.mem_of_getElem? h)
      · cases h
/-- Accept if block i of the point p answers k c: true of the real G when k c was derived from it (pid, ty, fd, a literal),
or is the default 0 of a block that is no call. -/
theorem oracle_supply (W : Validator) (a : Apart) (f : Few W) (p : Pt) (i : Fin 512) (k : Cfg → Wd 64) :
    Supply (guard W fun c _ g => (g p).map (· i) = some (k c)) :=
  guard_supply W _ a f fun c files A T N => by
    have one : ∀ j : Fin T, Pr (fun x : Coin × Tape T × (Fin N → Tape T) => x.2.1 j i = k c) ≤ 1 / 2 ^ 130 := fun j =>
      (Pr_sym (fun x : Coin × Tape T × (Fin N → Tape T) => x.2.1 j i) (k c) fun b =>
      ⟨fun x => (x.1, fun j i => Equiv.swap (k c) b (x.2.1 j i), x.2.2), fun x y e => by
        simp only [Prod.mk.injEq] at e
        exact Prod.ext e.1 (Prod.ext (funext fun j => funext fun i => (Equiv.swap (k c) b).injective (congrFun (congrFun e.2.1 j) i)) e.2.2),
        fun x e => by simp [show x.2.1 j i = k c from e]⟩).trans (by
          rw [show Fintype.card (Wd 64) = 256 ^ 64 from (card_vector 64).trans (by simp)]; norm_num)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans (mean_le (g := fun x => ∑ j : Fin T, if x.2.1 j i = k c then 1 else 0) fun x => ?_) ?_
    · split
      · rename_i h
        simp only [decide_eq_true_eq, Option.map_eq_some_iff] at h
        obtain ⟨y, m, e⟩ := h
        obtain ⟨j, rfl⟩ := G_src _ _ m
        exact le_trans (by rw [if_pos e]) (single_le_sum (f := fun j : Fin T => if x.2.1 j i = k c then (1 : ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (mem_univ j))
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    · rw [mean, sum_comm, sum_div]
      refine (sum_le_sum fun j _ => le_trans (le_of_eq ?_) (one j)).trans (by simp [div_eq_mul_inv])
      rw [Pr, mean]; congr; funext x; congr
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.oracle_supply
#print axioms ByteValidator.PlantedCases.coin_supply
