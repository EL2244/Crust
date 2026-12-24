import BlockCiphers.SchemeSecurity.Encryption.ComputingTreeSetSystems
import BlockCiphers.SchemeSecurity.Encryption.ExistenceOfSetSystems
import BlockCiphers.SchemeSecurity.Encryption.ExponentialTimeBounds
import ThreeXors.ThinTables.RunningTime.ComputingRecursiveTotal
import ThreeXors.ThinTables.RunningTime.DrawingCoordinateLabels

/-! The tree that a `Plan` prescribes on `n` coordinates, with its segments (`floor`), is computable in time `2 ^
O(n)`. Its labels and columns can be drawn from coins so that, for suitable parameters, the windows have large
intersections except with probability `2 ^ -J` (`Plan.exists_drawn`). -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Finset Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {τ : α → Shape} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] {C : α → Codes} [∀ a, (C a).IsCoded]

theorem UShape.exists_drawn_system (hτ : UShape e τ) (hC : UCodes e C) {floor : ∀ a, X a → (τ a).Floor}
    (hfloor : PTime e floor) (ka : ℕ) {w J : α → ℕ} (hw : PTime e w) (hJ : PTime e J) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → X a → (C a).Label)
      (col : ∀ a, V (b a) → X a → (τ a).Node → ∀ φ, Fin ((τ a).cols φ)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun p => Shape.system (floor p.1) (label p.1 p.2) (col p.1 p.2)) ∧
      ∀ a T m, ka < (τ a).half → ka * (τ a).h + ka ^ 2 < (τ a).steps + (τ a).h → Fintype.card (C a).Area ≤ m →
        Fintype.card (C a).Cell < m →
        Fintype.card (τ a).Floor * (Fintype.card (Lit (τ a).Node (C a)) + 1) ^ ka ≤ 2 ^ T →
        (∀ φ, 8 * (T + w a + 2) * (4 * m ^ 2 * (τ a).cols φ) ^ (2 * ka) ≤ #{x | floor a x = φ} * (τ a).t ^ (2 * ka)) →
        Rare (J a) fun y => ¬(Shape.system (floor a) (label a y) (col a y)).Meets ka (w a) := by
  have points := hfloor.listed
  have nodes := hτ.nodes
  have floors := hτ.floors
  have cols := hτ.cols
  have coins : Drawable e fun a => X a → (τ a).Coins (C a) :=
    .pi points (.prod (hC.pull _ ptree_ext).drawable_coins
      (.pi (by ptime) (.pi (by ptime) (Listed.drawable (by ptime)))))
  have system {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
      {ω : ∀ a, X (φ a) → (τ (φ a)).Coins (C (φ a))} (hω : PTime e' ω) :
      USystem e' fun a => Shape.system (floor (φ a)) (fun x => (ω a x).1.label) fun x => (ω a x).2 := by
    have hC := hC.pull φ hφ
    have := hω.listed
    exact (hτ.pull φ hφ).system hC (hfloor.pull φ hφ) (.lam this ((hC.pull _ ptree_ext).label hω.unlam.fst))
      (by ptime)
  obtain ⟨b, pick, hb, hpick, rare⟩ := coins.exists_pick
    (P := fun a ω => (Shape.system (floor a) (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka (w a))
    ((system _ ptree_ext .var).meets ka hw.weaken) hJ
  exact ⟨b, _, _, hb, system _ ptree_ext hpick, fun a T m blocks floors area cell count big =>
    rare a (Shape.rare_not_meets _ blocks floors area cell count big)⟩

end Pke.IndependentFactors
end
end

noncomputable section

namespace Pke.Keys

open Filter Unif Pke.IndependentFactors

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ}

namespace Plan

variable (p : Keys.Plan)

/-- An upper bound on the number of columns of every floor. -/
private def width (n : ℕ) : ℕ := p.t n * units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors

private theorem cols_le (n : ℕ) (φ : (p.shape n).Floor) : (p.shape n).cols φ ≤ p.width n := by
  have lt : (p.shape n).rank φ < p.floors := (Shape.rank_eq φ).trans_lt (Fin.is_lt _)
  exact Nat.mul_le_mul_left _ (le_trans (le_add_left (Nat.le_add_left ..)) (total_mono _ _ _ _ lt))

private theorem width_pow_le (n : ℕ) : (p.width n + 1) ^ p.t n ≤ (p.width n + 1) * 2 ^ n := by
  obtain ⟨U, hU⟩ : ∃ U, U = units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors := ⟨_, rfl⟩
  have floors : 1 ≤ p.floors := by unfold floors; exact Nat.succ_le_of_lt (by positivity)
  have log : Nat.log 2 n + 1 ≤ U := by
    rw [hU]
    refine le_trans ?_ (total_mono _ _ _ _ floors)
    refine le_trans ?_ (le_add_left (Nat.le_add_left ..))
    have := p.g_pos n
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    exact le_add_right (le_add_right ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right (p.w n) (Nat.succ_pos _))))
  rcases max_cases 1 (n / (U + 1)) with ⟨one, -⟩ | ⟨quot, -⟩
  · rw [t, ← hU, one, pow_one]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  · have room : p.t n * U ≤ n := by
      rw [t, ← hU, quot]
      exact (Nat.mul_le_mul_left _ U.le_succ).trans (Nat.div_mul_le_self ..)
    calc _ ≤ (2 ^ U) ^ p.t n := Nat.pow_le_pow_left ((((hU ▸ room :) : p.width n ≤ n).trans_lt
          (Nat.lt_pow_succ_log_self one_lt_two n)).trans_le (Nat.pow_le_pow_right two_pos log)) _
      _ ≤ 2 ^ n := by rw [← pow_mul']; exact Nat.pow_le_pow_right two_pos room
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

variable (hn : PTime e n)
include hn

theorem ptime_g : PTime e fun a => p.g (n a) := by
  unfold g wg wq
  ptime

theorem ptime_w : PTime e fun a => p.w (n a) := by
  unfold w
  ptime

theorem ptime_K : PTime e fun a => p.K (n a) := by
  unfold K
  ptime

private theorem ptime_pow_g : PTime e fun a => p.g (n a) ^ ((p.g (n a) + 1) * (2 * p.a) + 2) := by
  have hg := p.ptime_g hn
  refine .powNat hg (by ptime) (((hn.succ.pbound.mul (.const 2)).two_pow_of_le_log ((4 * p.a + 2) * 10)
    (m := fun a => (4 * p.a + 2) * ((Nat.log 2 (Nat.log 2 (n a)) + 2) * wg (Nat.log 2 (n a)))) fun a => ?_).of_le
      fun a => wg_pow_le _ _)
  have log : Nat.log 2 (n a) + 1 ≤ ((n a + 1) * 2).log2 := by
    rw [Nat.log2_eq_log_two, Nat.log_mul_base one_lt_two (Nat.succ_ne_zero _)]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((wg_cost _).trans (Nat.mul_le_mul_left _ log))

private theorem ptime_units {r : α → ℕ} (hr : PTime e r) (le : ∀ a, r a ≤ p.floors) :
    PTime e fun a => units p.ka (p.K (n a)) p.m (2 * p.a) (p.g (n a)) (p.w (n a)) (r a) :=
  have := p.ptime_g hn
  have := p.ptime_w hn
  have := p.ptime_K hn
  ptime_total (.mulNat (.mulNat (.const 4) (p.ptime_pow_g hn)) ‹_›) (by ptime) (by ptime) _ hr le

theorem ptime_t : PTime e fun a => p.t (n a) :=
  .maxNat (.const 1) (hn.divNat (p.ptime_units hn (.const _) fun _ => le_rfl).succ)

theorem ptime_u : PTime e fun a => p.u (n a) := (p.ptime_w hn).mulNat (p.ptime_t hn)

omit hn in
theorem ptime_two_pow_u (hk : 0 < p.k) : PTime (budget id) fun n => 2 ^ p.u n :=
  ptime_two_pow_of_eventually_le (p.ptime_u ptime_level) (p.eventually_fits.mono fun n h =>
    (Nat.le_mul_of_pos_left _ hk).trans (by have := h.short; omega))

variable (bd : PBound e fun a => 2 ^ n a)
include bd

theorem listed_index : Unif.Listed e fun a => p.Index (n a) :=
  have := p.ptime_g hn
  .prod (.const (Fin (2 * p.a))) (.subtype (.finset (.fin this) (((bd.mul bd).mul (.const 2)).of_le fun a => by
    rw [Nat.card_fin, ← pow_add, ← pow_succ]
    have := wg_le (Nat.log 2 (n a))
    have := Nat.log_le_self 2 (n a)
    exact Nat.pow_le_pow_right two_pos (show wg _ ≤ _ by omega)))
    (by ptime))

theorem uShape : UShape e fun a => p.shape (n a) := by
  have width : PTime e fun a => p.width (n a) := (p.ptime_t hn).mulNat (p.ptime_units hn (.const _) fun _ => le_rfl)
  have sets := (width.succ.pbound.mul bd).of_le fun a => p.width_pow_le (n a)
  refine ⟨.const _, .const _, .const _, p.ptime_t hn, .lam (.const (p.shape 0).Floor) ?_,
    (sets.pull _ ptree_ext).of_le fun q => Nat.pow_le_pow_left (Nat.succ_le_succ (p.cols_le ..)) _,
    (((((PBound.const p.floors).mul sets).add (.const 1)).pow
      (2 * (p.ka + 1) * (p.ka * (2 * p.a + p.ka) + 1))).of_le fun a => Nat.pow_le_pow_left
      (Nat.succ_le_succ ((Shape.card_step_le fun φ => (p.cols_le _ φ).trans (Nat.le_succ _)).trans_eq ?_)) _)⟩
  · have hn' := hn.weaken (ι := fun a => (p.shape (n a)).Floor)
    exact (p.ptime_t hn').mulNat (.mulNat (.mulNat (.mulNat (.const 4) (p.ptime_pow_g hn')) (p.ptime_g hn'))
      (.addNat (.addNat ((p.ptime_w hn').mulNat (((PTime.const 8).mulNat (p.ptime_K hn')).addNat (.const 1)))
        (.const 3))
        (p.ptime_units hn' (by ptime)
        fun q => ((Shape.rank_eq q.2).trans_lt (Fin.is_lt _)).le)))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl

theorem ptime_floor : PTime e fun a => p.floor (n a) := by
  have up := ptree_ext (e := e) (ι := fun a => Fin (n a))
  have hn' := hn.pull _ up
  refine .lam (.fin hn) (((p.uShape hn bd).pull _ up).floorOf (fun _ => p.ka.succ_pos) ?_ .var)
  exact (p.ptime_t hn'.weaken).mulNat (p.ptime_units hn'.weaken .var fun q => q.2.2.le)

/-- Labels and columns are computed from coins. Where the tree fits and the codes are small, all terms are
large except for a fraction `2 ^ -J` of the coins. -/
theorem exists_drawn {C : α → Codes} [∀ a, (C a).IsCoded] (hC : UCodes e C) {J : α → ℕ} (hJ : PTime e J) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → Fin (n a) → (C a).Label) (col : ∀ a, V (b a) → p.Cols (n a)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun q => p.system (label q.1 q.2) (col q.1 q.2)) ∧
      ∀ a N, (p.shape (n a)).Fits (p.floor (n a)) p.ka (p.K (n a)) p.m p.a (p.g (n a)) (p.u (n a)) →
        p.ka * (N + 4) < p.k →
        (C a).Small p.m N (p.u (n a)) →
        Rare (J a) fun y => ¬(p.system (label a y) (col a y)).Meets p.ka (10 * (p.K (n a) * p.u (n a))) := by
  have := p.ptime_u hn
  have := p.ptime_K hn
  obtain ⟨b, label, col, hb, system, rare⟩ := (p.uShape hn bd).exists_drawn_system hC (p.ptime_floor hn bd) p.ka
    (w := fun a => 10 * (p.K (n a) * p.u (n a))) (by ptime) hJ
  exact ⟨b, label, col, hb, system, fun a N h hk small => rare a _ _ h.blocks h.floors small.area small.cell
    ((Nat.mul_le_mul_right _ h.card_floor).trans
      (Shape.two_pow_mul_card_lit_le (hk.trans_le (p.k_le _)) small h.chunk h.parts h.card_node)) h.big⟩

end Plan

end Pke.Keys
