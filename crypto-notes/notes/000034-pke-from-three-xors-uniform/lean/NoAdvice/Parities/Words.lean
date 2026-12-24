import NoAdvice.Parities.Level
import ThreeXors.AnyPredicate.NoisyParities.RepeatedComposition

/-! # Composing the levels

Each level stretches a table of words by a power 1 + 1/d and shortens the words by a constant factor. After a constant
number of levels we have a pseudorandom table, each of whose entries is, up to a rare error, one fixed function of a
constant number of words of the seed. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif NoisyParity
open Pke.LocalGenerators (lenAt lenAt_le le_lenAt)

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {k r b d K K' : ℕ} {P : V k → F2} {n m lo h h' h₁ h₂ z : α → ℕ}
  {δ δ' ε ε' : α → ℝ}

/-- A table G of 2^n words of h' bits has advantage ε, given its public index. Except with probability δ, an entry is
the function Φ of at most K words of the seed, which has 2^lo words of h bits. The index determines which ones. -/
def LocalWords (e : α → Unif.Tree) (K : ℕ) (n lo h h' : α → ℕ) (δ ε : α → ℝ) : Prop :=
  ∃ (Sl : Type) (_ : Coded Sl) (_ : Fintype Sl) (_ : Nonempty Sl) (W S : CoinSpace α)
    (ptr : ∀ a, W.T a → V (n a) → Sl → V (lo a)) (G : ∀ a, W.T a → (V (lo a) → V (h a)) → S.T a → V (n a) → V (h' a))
    (Φ : ∀ a, S.T a → (Sl → V (h a)) → V (h' a)), Fintype.card Sl ≤ K ∧ Fair e W.T ∧ Coins e S.T ∧
    PTime (ext e W.T) (fun p => ptr p.1 p.2) ∧
    PTime (ext (ext (ext e W.T) fun p => V (lo p.1) → V (h p.1)) fun q => S.T q.1.1)
      (fun s => G s.1.1.1 s.1.1.2 s.1.2 s.2) ∧
    PTime (ext (ext e S.T) fun p => Sl → V (h p.1)) (fun q => Φ q.1.1 q.1.2 q.2) ∧
    Advantage e ε (fun a => law fun ω : W.T a × (V (lo a) → V (h a)) × S.T a => (ω.1, G a ω.1 ω.2.1 ω.2.2))
      (fun _ => unif _) ∧
    ∀ a w x, ((unif ((V (lo a) → V (h a)) × S.T a)).pr fun ω =>
      G a w ω.1 ω.2 x ≠ Φ a ω.2 fun q => ω.1 (ptr a w x q)) ≤ δ a

namespace LocalWords

theorem mono (H : LocalWords e K n lo h h' δ ε) (hK : K ≤ K') (hδ : ∀ a, δ a ≤ δ' a) (hε : ∀ a, ε a ≤ ε' a) :
    LocalWords e K' n lo h h' δ' ε' :=
  let ⟨Sl, i, j, l, W, S, ptr, G, Φ, few, hW, hS, hptr, hG, hΦ, weak, rare⟩ := H
  ⟨Sl, i, j, l, W, S, ptr, G, Φ, few.trans hK, hW, hS, hptr, hG, hΦ, weak.mono hε,
    fun a w x => (rare a w x).trans (hδ a)⟩

/-- The seed itself. -/
theorem seed (hlo : LogSize e lo) : LocalWords e 1 lo lo h h (fun _ => 0) fun _ => 0 := by
  have := hlo.cube
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, ⟨fun _ => F2⟩, ⟨fun _ => Unit⟩, fun _ _ x _ => x,
    fun _ _ y _ => y, fun _ _ v => v (), by simp, .const, .const _, by ptime, by ptime, by ptime,
    Secure.of_eq fun a => ?_, fun a _ _ => (pr_eq_zero _ fun _ ne => ne rfl).le⟩
  exact law_pair_unif (Y := fun _ (p : (V (lo a) → V (h a)) × Unit) => p.1) law_id fun _ => law_fst fun y => y

/-- One more level. -/
theorem succ (H : LocalWords e K n lo h h₁ δ ε) (samples : NoisySamples e P r b n m ε') (noise : 2 * r ≤ b)
    (hn : LogSize e n) (hm : LogSize e m) (hlo : LogSize e lo) (hh₁ : LogSize e h₁) (hh₂ : LogSize e h₂)
    (long : ∀ a, 16 * (b + 1) ^ 2 * (h₂ a + z a) ≤ h₁ a) (pos : ∀ a, 0 ≤ ε a) (pos' : ∀ a, 0 ≤ ε' a) :
    LocalWords e (k * K + 1) m lo h h₂ (fun a => k * δ a + 1 / 2 ^ z a) fun a => ε a + h₁ a * ε' a := by
  obtain ⟨Sl, _, _, _, W, S, ptr, G, Φ, few, hW, hS, hptr, hG, hΦ, weak, rare⟩ := H
  obtain ⟨W', place, hW', hplace, weak'⟩ := samples
  obtain ⟨Θ, draw, D, hΘ, hdraw, hD, rare', removes⟩ := exists_level noise hh₁ hh₂ long
  have := hm.cube
  have := hlo.ptime
  have := hh₁.ptime
  have := hW'.coins
  have := Coins.of_listed hΘ
  let out (a) (w : W'.T a) (g : V (n a) → V (h₁ a)) (σ : V (h₁ a) × (V (m a) → Θ.T a)) (x : V (m a)) : V (h₂ a) :=
    draw a (mix P σ.1 fun j => g (place a w x j)) (σ.2 x)
  refine ⟨Option (Fin k × Sl), inferInstance, inferInstance, inferInstance, ⟨fun a => W.T a × W'.T a⟩,
    ⟨fun a => S.T a × V (h₁ a) × (V (m a) → Θ.T a)⟩, fun a w x o => o.elim 0 fun q => ptr a w.1 (place a w.2 x q.1) q.2,
    fun a w y σ => out a w.2 (G a w.1 y σ.1) σ.2,
    fun a σ v => D a (mix P σ.2.1 fun j => Φ a σ.1 fun q => v (some (j, q))), by simpa using Nat.mul_le_mul_left k few,
    hW.prod hW', by dsimp only; ptime, by dsimp only; ptime, by dsimp only; unfold out; ptime, by dsimp only; ptime, ?_,
    fun a w x => ?_⟩
  -- First the old words become uniform, and then the new ones.
  · have inner := Advantage.draw_map (Y := fun a (q : W.T a × (V (n a) → V (h₁ a))) => q) weak pos
      (fun a (ξ : W'.T a × V (h₁ a) × (V (m a) → Θ.T a)) q => ((q.1, ξ.1), out a ξ.1 q.2 ξ.2)) (by ptime)
      (by unfold out; ptime)
    have outer := Advantage.draw_map (Y := fun a (q : W'.T a × (V (m a) → V (h₂ a))) => q)
      (removes P place hn hm.cube hplace pos' weak') (fun a => mul_nonneg (Nat.cast_nonneg _) (pos' a))
      (fun a (w : W.T a) q => ((w, q.1), q.2)) hW.coins (by ptime)
    refine (inner.congr (fun a => ?_) fun a => ?_).trans (outer.congr (fun _ => rfl) fun a => ?_)
    · exact Eq.trans rfl (law_equiv (⟨fun ω => ((ω.1.2, ω.2.2.2), ω.1.1, ω.2.1, ω.2.2.1),
        fun p => ((p.2.1, p.1.1), p.2.2.1, p.2.2.2, p.1.2), fun _ => rfl,
        fun _ => rfl⟩ : ((W.T a × W'.T a) × (V (lo a) → V (h a)) × S.T a × V (h₁ a) × (V (m a) → Θ.T a)) ≃
        ((W'.T a × V (h₁ a) × (V (m a) → Θ.T a)) × W.T a × (V (lo a) → V (h a)) × S.T a))
        fun p => ((p.2.1, p.1.1), out a p.1.1 (G a p.2.1 p.2.2.1 p.2.2.2) p.1.2))
    · exact law_equiv (⟨fun p => ((p.2.1, p.2.2.2), p.1, p.2.2.1), fun p => (p.2.1, p.1.1, p.2.2, p.1.2), fun _ => rfl,
        fun _ => rfl⟩ : (W.T a × W'.T a × (V (n a) → V (h₁ a)) × V (h₁ a) × (V (m a) → Θ.T a)) ≃
          ((W'.T a × V (h₁ a) × (V (m a) → Θ.T a)) × W.T a × (V (n a) → V (h₁ a))))
        fun p => ((p.2.1, p.1.1), out a p.1.1 p.2.2 p.1.2)
    · exact (law_bijective (Equiv.prodAssoc (W.T a) (W'.T a) (V (m a) → V (h₂ a))).symm.bijective).symm
  -- An entry is wrong only if one of its k old words is wrong, or the walk errs.
  · let Ω := (V (lo a) → V (h a)) × S.T a × V (h₁ a) × (V (m a) → Θ.T a)
    let Errs (j : Fin k) (ω : (V (lo a) → V (h a)) × S.T a) : Prop :=
      G a w.1 ω.1 ω.2 (place a w.2 x j) ≠ Φ a ω.2 fun q => ω.1 (ptr a w.1 (place a w.2 x j) q)
    -- Because of the shift, the walk reads a uniform word.
    let read (ω : Ω) : V (h₁ a) × Θ.T a := (mix P ω.2.2.1 fun j => G a w.1 ω.1 ω.2.1 (place a w.2 x j), ω.2.2.2 x)
    have uniform : law read = unif _ := law_prod_const fun y => law_prod_const (X := fun ω => read (y, ω)) fun σ =>
      law_pair_unif (X := fun s : V (h₁ a) => s + fun t => P fun j => G a w.1 y σ (place a w.2 x j) t)
        (Y := fun _ (θ : V (m a) → Θ.T a) => θ x) (law_add_right _) fun _ => law_apply x
    have old : (law fun ω : Ω => (ω.1, ω.2.1)) = unif _ := law_pair_unif (X := fun y : V (lo a) → V (h a) => y)
      (Y := fun _ (p : S.T a × V (h₁ a) × (V (m a) → Θ.T a)) => p.1) law_id fun _ => law_fst fun σ => σ
    have below := (unif Ω).pr_exists_le_card_mul_const (E := fun j ω => Errs j (ω.1, ω.2.1)) (p := δ a)
      fun j => (congrArg (·.pr (Errs j)) old).trans_le (rare a w.1 (place a w.2 x j))
    rw [Fintype.card_fin] at below
    have here : ((unif Ω).pr fun ω => draw a (read ω).1 (read ω).2 ≠ D a (read ω).1) ≤ 1 / 2 ^ z a :=
      (congrArg (·.pr fun q => draw a q.1 q.2 ≠ D a q.1) uniform).trans_le (rare' a)
    refine le_trans (Law.pr_mono _ fun ω ne => ?_) (((unif Ω).pr_or_le _ _).trans (add_le_add below here))
    refine (Classical.em _).imp id fun none eq => ne (eq.trans (congrArg (fun v => D a (mix P ω.2.2.1 v)) ?_))
    exact funext fun j => Classical.not_not.1 fun ne => none ⟨j, ne⟩

end LocalWords

/-- After t levels the words have shrunk by the factor C^t, where C = 32 (b + 1)². -/
theorem NoisyGenerator.localWords (gen : NoisyGenerator e P r b d lo ε) (noise : 2 * r ≤ b) (pos : ∀ a, 0 ≤ ε a)
    (hn : LogSize e n) (hlo : LogSize e lo) (hz : LogSize e z) (le : ∀ a, lo a ≤ n a) {C R : ℕ}
    (hC : C = 32 * (b + 1) ^ 2) (t j : ℕ) (sum : t + j = R) :
    LocalWords e ((k + 1) ^ t) (fun a => lenAt d (n a) (lo a) t) lo (fun a => C ^ R * z a) (fun a => C ^ j * z a)
      (fun a => ((k + 1) ^ t : ℕ) * (1 / 2 ^ z a)) fun a => (t * (C ^ R * z a) : ℕ) * ε a := by
  have size (t : ℕ) : LogSize e fun a => lenAt d (n a) (lo a) t := by
    induction t with
    | zero => exact hlo
    | succ t ih => exact hn.of_le ((ih.add (ih.div_const d)).ptime.minNat hn.ptime) fun a => lenAt_le (le a) _
  induction t generalizing j with
  | zero =>
    obtain rfl : j = R := by omega
    exact (LocalWords.seed hlo).mono (by simp) (fun _ => by positivity) fun _ => by simp
  | succ t ih =>
    have count : k * (k + 1) ^ t + 1 ≤ (k + 1) ^ (t + 1) := by
      have : 0 < (k + 1) ^ t := Nat.pow_pos k.succ_pos
      rw [pow_succ, mul_add, mul_one, mul_comm k]
      omega
    have samples := (gen .refl (size t) fun a => le_lenAt (le a) t).fewer ((size t).add ((size t).div_const d))
      (size (t + 1)) fun _ => min_le_left ..
    refine ((ih (j + 1) (by omega)).succ (z := z) samples noise (size t) (size _) hlo (hz.const_mul _) (hz.const_mul _)
      (fun a => ?_) (fun a => mul_nonneg (Nat.cast_nonneg _) (pos a)) pos).mono count (fun a => ?_) fun a => ?_
    · have : z a ≤ C ^ j * z a := Nat.le_mul_of_pos_left _ (by rw [hC]; positivity)
      calc _ ≤ 16 * (b + 1) ^ 2 * (2 * (C ^ j * z a)) := Nat.mul_le_mul_left _ (by omega)
        _ = C ^ j * (32 * (b + 1) ^ 2) * z a := by ring
        _ = _ := by rw [← hC, pow_succ]
    · have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 count) (show (0 : ℝ) ≤ 1 / 2 ^ z a by positivity)
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul, one_mul, mul_assoc] at this
    · have : C ^ (j + 1) * z a ≤ C ^ R * z a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by rw [hC]; positivity) (by omega))
      rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by rw [add_mul t, one_mul]; omega)) (pos a)

end NoAdvice
