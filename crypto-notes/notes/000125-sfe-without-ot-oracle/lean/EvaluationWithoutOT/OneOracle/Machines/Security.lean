import EvaluationWithoutOT.OneOracle.Machines.Listing

/-!
# Security against all adversaries at once

An adversary of size `s` is a program with `poly(s)` queries and a description of `poly(s)` bits. If it is rare for any
one such program to win a game, then by a union bound none of them does. This is the last step of Proposition 6.10.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared Filter
open Cryptography (QueryAlg)

variable {Ω Q R α β ι : Type}

/-- A security game. At the security parameter `κ` and with the oracle `o`, the deterministic adversary `A` has the
payoff `win κ o A`. It should not do noticeably better than `par κ`. -/
structure Game (Q R α β : Type) where
  win : ℕ → (Q → R) → (α → β) → ℝ
  par : ℕ → ℝ

/-- The game runs the adversary only on inputs of polynomial length. -/
def Game.ShortInputs [Coded α] (g : Game Q R α β) : Prop :=
  ∃ b, PolyBounded b ∧ ∀ κ o (A A' : α → β), (∀ x, codeLength x ≤ b κ → A x = A' x) → g.win κ o A = g.win κ o A'

/-- The payoff of an adversary who uses the same oracle. -/
def Game.payoff (g : Game Q R α β) (κ : ℕ) (A : α → QueryAlg Q R β) (o : Q → R) : ℝ := g.win κ o fun x => (A x).run o

/-- The game, played with `o`, has security `T` against machines that have the oracle `O`. -/
def Game.Secure [Coded α] [Coded β] (g : Game Q R α β) (o : Q → R) (O : Oracle) (T : ℕ → ℕ) : Prop :=
  WithSecurity O T fun κ A ε => A.ex (g.win κ o) ≤ g.par κ + ε

namespace RandomOracle
variable (W : RandomOracle Ω Q R)

/-! ## The union bound -/

/-- `P` holds outside a family of rare events, with room to spare for one more such family. -/
def Mostly (P : Ω → Prop) : Prop :=
  ∃ E : BitString → Set Ω, (∀ d, W.Rare (d.length + 1) (E d)) ∧ ∀ ω, (∀ d, ω ∉ E d) → P ω

/-- For each adversary with `t` queries, it is rare that its payoff is above par by `poly(t) / T κ`. -/
def RarelyWon (T : ℕ → ℕ) (g : Game Q R α β) : Prop :=
  ∃ b, PolyBounded b ∧ ∀ᶠ κ in atTop, ∀ t ≥ κ, ∀ A : α → QueryAlg Q R β, (∀ x, (A x).AsksWithin (W.cheap t) t) →
    W.Rare t {ω | g.par κ + (b t : ℝ) / T κ < g.payoff κ A (W.answer ω)}

open Classical in
/-- An algorithm of cost `t` for `f`, if there is one. -/
def algorithm [Nonempty β] (ok : Set Q) (t : ℕ) (f : (Q → R) → β) : QueryAlg Q R β :=
  if h : W.Affords ok t f then Exists.choose h else .ret Classical.ofNonempty

variable {W} {P P' : Ω → Prop} {ok : Set Q} {t : ℕ}

theorem algorithm_within [Nonempty β] (f : (Q → R) → β) : (W.algorithm ok t f).AsksWithin (ok ∩ W.cheap t) t := by
  unfold algorithm
  split_ifs with h
  exacts [(Exists.choose_spec h).1, QueryAlg.asksWithin_ret _]

theorem Affords.run_algorithm [Nonempty β] {f : (Q → R) → β} (h : W.Affords ok t f) (o : Q → R) :
    (W.algorithm ok t f).run o = f o := by
  rw [algorithm, dite_eq_left h]
  exact (Exists.choose_spec h).2 o

theorem Mostly.mono (h : W.Mostly P) (imp : ∀ ω, P ω → P' ω) : W.Mostly P' :=
  let ⟨E, rare, h⟩ := h
  ⟨E, rare, fun ω avoids => imp ω (h ω avoids)⟩

theorem Mostly.exists_both (h : W.Mostly P) (h' : W.Mostly P') : ∃ ω, W.Typical ω ∧ P ω ∧ P' ω := by
  obtain ⟨E, rare, h⟩ := h
  obtain ⟨E', rare', h'⟩ := h'
  obtain ⟨ω, typical, avoids⟩ := W.avoid (fun | [] => ∅ | false :: d => E d | true :: d => E' d)
    fun | [] => W.rare_empty _ | false :: d => rare d | true :: d => rare' d
  exact ⟨ω, typical, h ω fun d => avoids (false :: d), h' ω fun d => avoids (true :: d)⟩

/-- The number of queries that we allow a program with the description `d`. -/
def budget [Coded ι] (d : ι) : ℕ := (codeLength d + 1) * (codeLength d + 1)

theorem le_budget [Coded ι] {d : ι} {n : ℕ} (h : n ≤ codeLength d) : n ≤ budget d ∧ n * n ≤ budget d :=
  have : n * n ≤ budget d := Nat.mul_le_mul (by omega) (by omega)
  ⟨(Nat.le_mul_self n).trans this, this⟩

theorem mostly_forall [Coded ι] {P : ι → Ω → Prop} (h : ∀ d, W.Rare (budget d) {ω | ¬P d ω}) :
    W.Mostly fun ω => ∀ d, P d ω := by
  refine ⟨fun z => {ω | ∃ d, encode d = z ∧ ¬P d ω}, fun z => ?_, fun ω avoids d =>
    by_contra fun no => avoids _ ⟨d, rfl, no⟩⟩
  by_cases code : ∃ d : ι, encode d = z
  · obtain ⟨d, rfl⟩ := code
    exact W.rare_mono (h d) (Nat.le_mul_self _) fun ω ⟨_, e, no⟩ => encode_injective e ▸ no
  · exact W.rare_mono (W.rare_empty _) le_rfl fun ω ⟨d, e, _⟩ => code ⟨d, e⟩

/-! ## Games -/

/-- Let each `B τ` be built thriftily from the random oracle. Then a game that is rarely won is secure relative to every
oracle that looks like some `B τ` up to each length `|τ|`. The string `τ` counts as part of the adversary's advice. -/
theorem mostly_secure [Coded α] [Coded β] [Nonempty β] [Coded ι] {B : BitString → (Q → R) → Oracle} {T : ℕ → ℕ}
    {g : ι → Game Q R α β} (thrifty : ∀ τ, W.Thrifty Set.univ (B τ)) (short : ∀ i, (g i).ShortInputs)
    (rare : ∀ i, W.RarelyWon T (g i)) :
    W.Mostly fun ω => ∀ O, (∀ n, ∃ τ : BitString, τ.length = n ∧ AgreeUpTo n (B τ (W.answer ω)) O) →
      ∀ i, (g i).Secure (W.answer ω) O T := by
  simp only [RarelyWon, eventually_atTop] at rare
  choose b hb start rare using rare
  -- The union bound is over the game, the machine, `κ`, the advice, the coins and `τ`.
  let loses : ι × Machine × ℕ × BitString × BitString × BitString → ℕ → Ω → Prop
    | (i, M, κ, advice, r, τ), t, ω => start i ≤ κ →
      (g i).payoff κ (fun x => W.algorithm Set.univ t fun o => M.run (B τ o) (κ, advice, r, x)) (W.answer ω) ≤
        (g i).par κ + (b i t : ℝ) / T κ
  refine (mostly_forall (P := fun d => loses d (budget d)) ?_).mono fun ω all O built i f hf => ?_
  · rintro ⟨i, M, κ, advice, r, τ⟩
    by_cases large : start i ≤ κ
    · exact W.rare_mono (rare i κ large (budget (i, M, κ, advice, r, τ))
        (le_budget (by simp only [codeLength_mk, codeLength_unary]; omega)).1 _ fun _ =>
          (algorithm_within _).mono (fun _ h => h.2) le_rfl) le_rfl fun ω no => not_le.1 fun le => no fun _ => le
    · exact W.rare_mono (W.rare_empty _) le_rfl fun ω no => no fun h => absurd h large
  -- An adversary of size `s` reads `n s` bits, and has a description of `ℓ s` bits.
  obtain ⟨M, time, htime, rfl, reads⟩ := exists_machine hf
  obtain ⟨len₀, hlen₀, short⟩ := short i
  obtain ⟨len, hlen, len_mono, len_le⟩ := hlen₀.exists_monotone
  obtain ⟨loss, hloss, loss_mono, loss_le⟩ := (hb i).exists_monotone
  let n (s : ℕ) := time (4 * s + len s + 6)
  let ℓ (s : ℕ) := codeLength i + codeLength M + 4 * s + 4 * n s + 10
  have hℓ : PolyBounded ℓ := by dsimp only [ℓ, n]; fun_prop
  obtain ⟨c, hc⟩ := (hloss.comp (hℓ.mul hℓ)).exists_le_pow
  refine ⟨c, eventually_atTop.2 ⟨start i + 2, fun κ large advice coins => ?_⟩⟩
  dsimp only
  rw [Law.ex_map]
  refine Law.ex_le_const_support _ fun r hr => ?_
  obtain rfl := length_of_mem_randomString hr
  obtain ⟨s, hs⟩ : ∃ s, s = advice.length + r.length + κ := ⟨_, rfl⟩
  obtain ⟨τ, hτ, agree⟩ := built (n s)
  have adviceCode := codeLength_bitString (le_refl advice.length)
  have coinsCode := codeLength_bitString (le_refl r.length)
  have size : n s ≤ codeLength (i, M, κ, advice, r, τ) ∧ codeLength (i, M, κ, advice, r, τ) + 1 ≤ ℓ s := by
    have upper := codeLength_bitString hτ.le
    have lower := length_lt_codeLength τ
    simp only [codeLength_mk, codeLength_unary, ℓ]; omega
  -- On the game's inputs it cannot tell `O` from `B τ`, so it is one of the programs in the union bound.
  refine le_trans (le_of_eq (short κ _ _ _ fun x hx => ?_)) (le_trans (all (i, M, κ, advice, r, τ) (by omega)) ?_)
  · have reads : Reads (n s) fun O => (M.run O (κ, advice, r, x) : β) := reads _ _ <| by
      have := (len_le κ).trans (len_mono (by omega : κ ≤ s))
      simp only [codeLength_mk, codeLength_unary]; omega
    exact ((((thrifty τ).affords reads (le_budget size.1).2).run_algorithm _).trans (reads.eq agree)).symm
  · refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
    have := (loss_le _).trans ((loss_mono (Nat.mul_le_mul size.2 size.2)).trans (hc s (by omega)))
    rw [hs] at this
    exact_mod_cast this

end RandomOracle
end EvaluationWithoutOT
