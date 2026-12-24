import ShannonKEM.Quantum.Planting.HiddenMessage
/-!
# A guess has only one salt

The chance of guessing the message of a challenge is proportional to the share of the queries that carry
its salt. The shares of different challenges are measured in different games, so they cannot yet be
added. But a share can be observed by halted runs. These cannot tell the detached game from the planted
one, nor, if decoding is hard, the planted game from the one with a uniform key. That game is the same
for all challenges, and in it the shares add up to at most 1.
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM.Planting
open Classical Sum Function Params Chain Reprogramming
variable {L : QuantumLevel} {S m : ℕ} {r : Resources} (X : L.params.Implementation) (n : Fin S)
  (φ : FlagRule m) (real : Bool) (seed ζ : Seed) (xs : Fin S → L.params.Point)

theorem le_of_sqrt_le {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : √p ≤ √q + d) :
    p ≤ 65 / 64 * q + 65 * d ^ 2 := by
  linarith [pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2, Real.sq_sqrt hp, Real.sq_sqrt hq,
    sq_nonneg (√q - 64 * d)]

theorem ex_newMessage (F : (Fin S → L.params.Point) → ℝ) :
    (unif _).ex (fun xs => (newMessage n xs).ex F) = (unif _).ex F := by
  have part : IsPart (fun xs : Fin S → L.params.Point => xs n ∘ inr)
      fun xs μ => update xs n (xs n ∘ inl ⧺ μ) := ⟨by simp, by simp, by simp⟩
  rw [ex_redraw part F]
  exact Law.ex_comm ..

theorem ex_clashes (hS : S ≤ 2 ^ 20) : (unif (Fin S → L.params.Point)).ex (clashes n) ≤ 1 / 2 ^ 236 := by
  have each (s) : (unif (Fin S → L.params.Point)).pr (fun xs => s ≠ n ∧ xs s ∘ inl = xs n ∘ inl) ≤
      1 / 2 ^ 256 := by
    have part : IsPart (fun xs : Fin S → L.params.Point => xs n ∘ inl)
        fun xs salt => update xs n (salt ⧺ xs n ∘ inr) := ⟨by simp, by simp, by simp⟩
    refine part.pr_le fun xs => pr_bits_le fun a b ⟨ne, ha⟩ ⟨_, hb⟩ => ?_
    simp only [update_self, update_of_ne ne] at ha hb
    exact ha.symm.trans hb
  have : (S : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hS
  refine (Law.ex_sum ..).trans_le ((Finset.sum_le_sum fun s _ => each s).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem ex_slip (hS : S ≤ 2 ^ 20) : (unif (Fin S → L.params.Point)).ex (slip n) ≤ 1 / 2 ^ 298 := by
  unfold slip
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul]
  linarith [ex_clashes (L := L) n hS]

theorem sum_salts_le (v : Bits (Fin 256)) : ∑ n, oneIf (v = xs n ∘ inl) ≤ 1 + ∑ n, clashes n xs := by
  by_cases h : ∃ n, v = xs n ∘ inl
  swap
  · exact le_add_of_le_of_nonneg (sum_oneIf_le_one fun a _ e => (h ⟨a, e⟩).elim)
      (Finset.sum_nonneg fun n _ => clashes_nonneg n xs)
  obtain ⟨n, rfl⟩ := h
  refine le_trans ?_ (add_le_add (sum_oneIf_le_one (A := (· = n)) fun _ _ a b => a.trans b.symm)
    (Finset.single_le_sum (fun n _ => clashes_nonneg n xs) (Finset.mem_univ n)))
  rw [clashes, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases e : s = n
  · exact le_add_of_le_of_nonneg (oneIf_mono fun _ => e) (oneIf_nonneg _)
  · exact le_add_of_nonneg_of_le (oneIf_nonneg _) (oneIf_mono fun h => ⟨e, h.symm⟩)

def uniformKeyViews : Law (View (L.queries.flagged m) (L.params.Challenge S)) :=
  (unif (Bits (Fin L.params.ℓA × Fin L.params.k))).bind fun y => (unif L.params.Hash).bind fun H =>
    views X n φ real (simulatedStage H (seed ⧺ y) ζ xs)

variable (r) (E : QuantumProgram (L.queries.flagged m) (L.params.Challenge S) Unit)

/-- The load of the queries with a given salt. -/
def share (μ : Law (View (L.queries.flagged m) (L.params.Challenge S))) (salt : Bits (Fin 256)) : ℝ :=
  μ.ex fun u => E.load u.1 (layerFactor r L.params.κ) (saltWeight salt (saltPosition L)) u.2

theorem share_bind {α : Type} (μ : Law α) (ν salt) :
    share r E (μ.bind ν) salt = μ.ex fun a => share r E (ν a) salt := rfl

variable {r E} (hE : E.Within r)
include hE

theorem share_nonneg (μ salt) : 0 ≤ share r E μ salt :=
  Law.ex_nonneg _ _ fun _ => E.load_nonneg _ _ (layerFactor_nonneg hE _) fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (oneIf_nonneg _)

theorem share_le (μ salt) : share r E μ salt ≤ totalLoad r L.params.κ :=
  Law.ex_le_const _ fun u => (E.load_mono _ _ (layerFactor_nonneg hE _) fun _ _ =>
    mul_le_of_le_one_right (Nat.cast_nonneg _) (oneIf_le_one _)).trans (load_le_total hE _ u.1 u.2)

theorem share_le_of_halted {μ ν : Law (View (L.queries.flagged m) (L.params.Challenge S))} {salt}
    {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ G : QuantumProgram (L.queries.flagged m) (L.params.Challenge S) Unit, G.Within r.halted →
      (∀ O (ω : L.queries.Weight) x, (∀ k q, 0 ≤ ω k q) →
        G.load O (layerFactor r L.params.κ) ω x ≤ E.load O (layerFactor r L.params.κ) ω x) →
      μ.ex (fun u => G.accepts u.1 u.2) ≤ a * ν.ex (fun u => G.accepts u.1 u.2) + b) :
    share r E μ salt ≤ a * share r E ν salt + totalLoad r L.params.κ * b :=
  load_le_of_halted (I := L.queries.flagged m) salt (saltPosition L) (show 1 ≤ 194 by decide)
    ⟨fun i => inr (inl i), fun _ _ e => inl.inj (inr.inj e)⟩ hE (layerFactor_nonneg hE _) hb μ ν a h

theorem guess_le_chainWork : 2 * (unitWeight L.params.κ / 2 ^ L.params.m * totalLoad r L.params.κ) ≤
    r.chainWork L.params.κ / 2 ^ L.params.m :=
  le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right (totalLoad_le_chainWork hE _) (by positivity))

/-- In one game, the challenges share the queries among them. -/
theorem sum_share_le (μ) :
    ∑ n, share r E μ (xs n ∘ inl) ≤ (1 + ∑ n, clashes n xs) * totalLoad r L.params.κ := by
  refine (Law.ex_sum ..).ge.trans (Law.ex_le_const _ fun u => le_trans ?_ (mul_le_mul_of_nonneg_left
    (load_le_total hE _ u.1 u.2)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun n _ => clashes_nonneg n xs))))
  rw [E.sum_load, ← E.load_const_mul]
  refine E.load_mono _ _ (layerFactor_nonneg hE _) fun k q => ?_
  simp only [saltWeight]
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_salts_le xs _) (Nat.cast_nonneg _)

theorem guess_le_share (μ : Law (View (L.queries.flagged m) (L.params.Challenge S))) (salt) :
    μ.ex (fun u => E.load u.1 (layerFactor r L.params.κ) (guessWeight salt) u.2) ≤
      unitWeight L.params.κ / 2 ^ L.params.m *
        (share r E μ salt + 1 / 2 ^ 26 * totalLoad r L.params.κ) := by
  rw [share, ← μ.ex_const (1 / 2 ^ 26 * _), ← μ.ex_add, ← μ.ex_const_mul]
  refine μ.ex_mono fun u => (E.load_const_mul ..).trans_le
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg (unitWeight_nonneg _) (by positivity)))
  rw [E.load_add, E.load_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (load_le_total hE ..) (by norm_num))

/-- **The distance to the detached game, in terms of the share in the game with a uniform key.** -/
theorem guess_le_uniform_share (hL : L.IsSpecified) (hS : S ≤ 2 ^ 20)
    (small : r.chainWork L.params.κ / 2 ^ L.params.m ≤ 1 / 2 ^ 13) {d : ℝ}
    (slots : ∀ G : QuantumProgram (L.queries.flagged m) (L.params.Challenge S) Unit, G.Within r.halted →
      ∀ xs, √((plantedViews X n φ real seed ζ xs).ex fun u => G.accepts u.1 u.2) ≤
        √((uniformKeyViews X n φ real seed ζ xs).ex fun u => G.accepts u.1 u.2) + d) :
    slip n xs + (detachedViews X n φ.blind real seed ζ xs).ex (fun u =>
      E.load u.1 (layerFactor r L.params.κ) (guessWeight (xs n ∘ inl)) u.2) ≤
    2 * slip n xs + unitWeight L.params.κ / 2 ^ L.params.m *
      (104 / 100 * (newMessage n xs).ex (fun xs =>
          share r E (uniformKeyViews X n φ real seed ζ xs) (xs n ∘ inl)) +
        (67 * d ^ 2 + 101 / 100 / 2 ^ 26) * totalLoad r L.params.κ) := by
  have hβ := layerFactor_nonneg hE L.params.κ
  have guess := guess_le_share hE (detachedViews X n φ.blind real seed ζ xs) (xs n ∘ inl)
  have slip0 : 0 ≤ slip n xs := by have := clashes_nonneg n xs; rw [slip]; positivity
  have guess0 := (detachedViews X n φ.blind real seed ζ xs).ex_nonneg _ fun u =>
    E.load_nonneg u.1 u.2 hβ (guessWeight_nonneg (xs n ∘ inl))
  generalize hg : (detachedViews X n φ.blind real seed ζ xs).ex (fun u =>
    E.load u.1 (layerFactor r L.params.κ) (guessWeight (xs n ∘ inl)) u.2) = g at guess guess0 ⊢
  have nonneg (μ : Law (View _ _)) (G : QuantumProgram (L.queries.flagged m) (L.params.Challenge S) Unit) :
      0 ≤ μ.ex fun u => G.accepts u.1 u.2 := μ.ex_nonneg _ fun _ => G.accepts_nonneg ..
  -- From the detached game to the planted one. The distance itself depends on the share.
  have attach : share r E (detachedViews X n φ.blind real seed ζ xs) (xs n ∘ inl) ≤
      65 / 64 * share r E ((newMessage n xs).bind (plantedViews X n φ real seed ζ)) (xs n ∘ inl) +
        totalLoad r L.params.κ * (65 * (2 * (slip n xs + g))) := by
    refine share_le_of_halted hE (by positivity) fun G within less => ?_
    have near := ((message_is_hidden X n φ real seed ζ xs hL hS within).mono (add_le_add le_rfl
      (((detachedViews X n φ.blind real seed ζ xs).ex_mono fun u =>
        less u.1 _ u.2 (guessWeight_nonneg (xs n ∘ inl))).trans_eq hg))).near'
      (.ex fun _ => G.isProbability ..) (.ex fun _ => G.isProbability ..)
    have := le_of_sqrt_le (nonneg ..) (nonneg ..) near.symm.sqrt_le
    rwa [Real.sq_sqrt (by positivity)] at this
  -- From the planted game to the one with a uniform key.
  have unplant : share r E ((newMessage n xs).bind (plantedViews X n φ real seed ζ)) (xs n ∘ inl) ≤
      (newMessage n xs).ex fun xs =>
        65 / 64 * share r E (uniformKeyViews X n φ real seed ζ xs) (xs n ∘ inl) +
        totalLoad r L.params.κ * (65 * d ^ 2) := by
    simp only [share_bind, newMessage, Law.ex_map, update_self, Sum.elim_comp_inl]
    refine Law.ex_mono _ fun μ => ?_
    exact share_le_of_halted hE (by positivity) fun G within _ =>
      le_of_sqrt_le (nonneg ..) (nonneg ..) (slots G within _)
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul] at unplant
  have weak := (guess_le_chainWork hE).trans small
  have u0 : 0 ≤ unitWeight L.params.κ / 2 ^ L.params.m := div_nonneg (unitWeight_nonneg _) (by positivity)
  generalize unitWeight L.params.κ / 2 ^ L.params.m = u at *
  linarith [mul_le_mul_of_nonneg_left attach u0, mul_le_mul_of_nonneg_left unplant u0,
    mul_le_mul_of_nonneg_right weak (add_nonneg slip0 guess0),
    mul_nonneg u0 (totalLoad_nonneg hE L.params.κ),
    mul_nonneg (sq_nonneg d) (mul_nonneg u0 (totalLoad_nonneg hE L.params.κ)),
    mul_nonneg u0 ((newMessage n xs).ex_nonneg _ fun xs =>
      share_nonneg hE (uniformKeyViews X n φ real seed ζ xs) (xs n ∘ inl))]

end ShannonKEM.KEM.Planting
