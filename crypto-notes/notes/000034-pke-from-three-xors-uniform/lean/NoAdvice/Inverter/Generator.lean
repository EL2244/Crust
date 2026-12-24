import NoAdvice.Hint.KeyHidden
import NoAdvice.Parities.Generator
import ThreeXors.AnyPredicate.ToParities.SumOfNoisyParities

/-! # Parities that are hard to predict give a generator

The next noisy parity has a correlation of at most n^(-1/d) with every guess. Add 8d independent copies, with the keys
side by side in one longer key. By the XOR lemma the correlation falls to n^-4, which is small enough for a hybrid
argument over all the outputs. The sums are again noisy parities. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Function

variable {r d : ℕ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2}

/-- A noisy parity is hard to guess from the earlier ones. -/
theorem ParitiesHard.next_bit [Coded N] {T : ℕ → ℕ} (h : ParitiesHard r ν d T)
    {α : Type} [HasInput α] {e : α → Unif.Tree}
    {u M : α → ℕ} (hu : PTime e fun a => 2 ^ u a) (budget : WithinBudget T u) (hM : PTime e M)
    (few : ∀ a, M a ≤ 2 ^ u a * 2 ^ (u a / d)) :
    HardToGuess (ext e fun a => Fin (M a)) (fun p => 1 / 2 ^ (u p.1 / d))
      (fun p (ω : (Fin (r + 1) → ZMod (2 ^ u p.1) → F2) × (Fin (M p.1) → (Fin (r + 1) → ZMod (2 ^ u p.1)) × N)) =>
        (fun i => (ω.2 i).1, splice p.2 (fun i => (noisyParity ν ω.1 (ω.2 i)).2) 0))
      fun p ω => (noisyParity ν ω.1 (ω.2 p.2)).2 := by
  refine (h.fewer (e := ext e fun a => Fin (M a)) hu.weaken (fun p => budget p.1) (.fin hM.weaken)
    fun p => by simpa using few p.1).image (fun _ => by positivity)
    (fun p (_ : N) y => (fun i => if i = p.2 then y.2 else (y.1 i).1, splice p.2 (fun i => (y.1 i).2) 0)) (fun _ => ν)
    (fun ⟨a, p⟩ => ?_) (by ptime) (by unfold splice; ptime)
  dsimp only
  let σ : N × Practice (Fin (r + 1)) N (Fin (M a)) (ZMod (2 ^ u a)) ≃
      ((Fin (r + 1) → ZMod (2 ^ u a) → F2) × (Fin (M a) → (Fin (r + 1) → ZMod (2 ^ u a)) × N)) ×
      (Fin (r + 1) → ZMod (2 ^ u a)) × N :=
    ⟨fun ω => ((ω.2.1, ω.2.2.1), ω.2.2.2, ω.1), fun ω => (ω.2.2, ω.1.1, ω.1.2, ω.2.1), fun _ => rfl, fun _ => rfl⟩
  refine Eq.trans (law_congr fun ω => ?_) ((law_equiv σ _).trans (law_comp (isPart_update p).snd.law_set _))
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (by simp [σ, noisyParity, answer]) <;>
    by_cases same : i = p <;> simp [σ, question, noisyParity, splice, same]

/-- **Noisy parities are a noisy local generator,** with an advantage of at most 1/n. -/
theorem exists_generator (r : ℕ) (pos : 0 < d) (noise : ((unif N).pr fun z => ν z = 1) < 1 / 2) :
    ∃ (k a b z₀ : ℕ), 2 * a ≤ b ∧ ∀ {T}, Regime T → ParitiesHard r ν d T →
      ∀ {α : Type} [HasInput α] (e : α → Unif.Tree) {z : α → ℕ}, (∀ a, z₀ ≤ z a) → WithinBudget T (fun a => z a / 2) →
        NoisyGenerator e (NoisyParity.xr k) a b (4 * d) z fun a => 1 / 2 ^ z a := by
  let _ := Coded.ofFinite N
  obtain ⟨a₀, b, rate, coin⟩ := NoisyPredicate.lf_coin _ _ (NoisyPredicate.lf_pile (8 * d) N ν noise)
  obtain ⟨k, ⟨block⟩⟩ : ∃ k, Nonempty (Fin k ≃ Fin (8 * d) × Fin (r + 1)) := ⟨_, ⟨finProdFinEquiv.symm⟩⟩
  refine ⟨k, a₀, b, 8 * d * (k + 1) + 2 * k, rate, fun {T} hT hard α₀ _ _ z large budget α _ e φ hφ U hU le => ?_⟩
  obtain ⟨u, hu, eu⟩ : ∃ u, LogSize e u ∧ ∀ a, U a = u a + k ∧ 8 * d * (k + 1) + k ≤ u a :=
    ⟨fun a => U a - k, hU.of_le (hU.ptime.subNat (.const k)) fun _ => Nat.sub_le .., fun a => by
      have := (large (φ a)).trans (le a); dsimp only; omega⟩
  have hm : LogSize e fun a => U a + U a / (4 * d) := hU.add (hU.div_const _)
  have exponents (a) : U a + U a / (4 * d) ≤ u a + u a / d ∧ z (φ a) + (U a + U a / (4 * d)) ≤ u a / d * (8 * d) := by
    obtain ⟨eq, big⟩ := eu a
    have h₁ : 8 * (k + 1) ≤ u a / d := (Nat.le_div_iff_mul_le pos).2 (by nlinarith)
    have h₂ : U a / (4 * d) * 2 ≤ u a / d :=
      (Nat.le_div_iff_mul_le pos).2 (by nlinarith [Nat.div_mul_le_self (U a) (4 * d)])
    have h₃ : 4 * u a ≤ u a / d * (8 * d) := by nlinarith [Nat.lt_mul_div_succ (u a) pos, Nat.zero_le (d * k)]
    have := Nat.div_le_self (u a) d
    have := le a
    omega
  obtain ⟨m, em⟩ : ∃ m : α → ℕ, m = fun a => U a + U a / (4 * d) := ⟨_, rfl⟩
  replace exponents : ∀ a, m a ≤ u a + u a / d ∧ z (φ a) + m a ≤ u a / d * (8 * d) := em ▸ exponents
  rw [← em] at hm ⊢
  have within : WithinBudget T u := fun a => (budget (φ a)).imp fun _ h =>
    ⟨h.1.trans (hT.mono (by have := eu a; have := le a; dsimp only; omega)), (hφ.same a).symm.trans h.2⟩
  have hn := hu.two_pow
  have hM := hm.two_pow
  have outputs := hm.cube
  have positions : Coins e fun a => ZMod (2 ^ u a) := .of_listed (by ptime)
  have sums := HardToGuess.sum_of_copies (θ := fun a => 1 / 2 ^ (u a / d)) (ν := fun _ => 8 * d)
    (X := fun a (ω : (Fin (r + 1) → ZMod (2 ^ u a) → F2) × (Fin (2 ^ m a) → (Fin (r + 1) → ZMod (2 ^ u a)) × N)) i =>
      (ω.2 i).1) (Y := fun a ω i => (noisyParity ν ω.1 (ω.2 i)).2)
    (hard.next_bit hn within hM fun a => (Nat.pow_le_pow_right two_pos (exponents a).1).trans_eq (pow_add ..))
    (fun _ => ⟨by positivity, (one_div_two_pow_le (Nat.zero_le _)).trans (by norm_num)⟩)
    (fun _ => (law_snd _).trans (law_pi_unif fun _ => law_fst (Ξ := N) fun S => S)) hM (.const _) (by ptime) (by ptime)
    (by unfold noisyParity; ptime [ptime_parity])
  -- Rename the outputs and the positions, and lay the blocks side by side.
  obtain ⟨row, hrow⟩ := outputs.exists_equiv (.fin hM) (by simp)
  obtain ⟨name, hname⟩ := hu.cube.exists_equiv (κ := fun a => ZMod (2 ^ u a)) (by ptime) (by simp)
  obtain ⟨lay, hlay⟩ :=
    Listed.exists_embedding (ι := fun a => (Fin (8 * d) × Fin (r + 1)) × ZMod (2 ^ u a)) (by ptime) hU.cube fun a => by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, ← Fintype.card_congr block]
      simpa [(eu a).1, pow_add, mul_comm] using Nat.mul_le_mul_left (2 ^ u a) (Nat.lt_two_pow_self (n := k)).le
  have := (PTime.equiv_symm (by ptime) hname).unlam
  replace hrow := hrow.unlam
  replace hname := hname.unlam
  replace hlay := hlay.unlam
  have hblock := PTime.of_finite (e := e) block
  have log := hu.ptime
  refine ⟨⟨fun a => V (m a) → Fin (8 * d) → Fin (r + 1) → V (u a)⟩,
    fun a w i j => lay a (block j, name a (w i (block j).1 (block j).2)), by dsimp only; ptime, by dsimp only; ptime,
    ((sums.map fun a y => (fun i l h => (name a).symm (y.1 l (row a i) h), fun i => y.2 (row a i))).mono
      fun a => ?_).congr (fun a => ?_) fun a => ?_⟩
  · rw [one_div_pow, ← pow_mul]
    exact mul_one_div_two_pow_le le_rfl (exponents a).2
  · let σ : (V (m a) → Fin (8 * d) → Fin (r + 1) → V (u a)) × ((Fin (8 * d) × Fin (r + 1)) × ZMod (2 ^ u a) → F2) ×
        (V (m a) → Fin (8 * d) → N) ≃
        (Fin (8 * d) → (Fin (r + 1) → ZMod (2 ^ u a) → F2) × (Fin (2 ^ m a) → (Fin (r + 1) → ZMod (2 ^ u a)) × N)) :=
      ⟨fun ω l => (fun h v => ω.2.1 ((l, h), v),
          fun i => (fun h => name a (ω.1 ((row a).symm i) l h), ω.2.2 ((row a).symm i) l)),
        fun ω => (fun i l h => (name a).symm (((ω l).2 (row a i)).1 h), fun p => (ω p.1.1).1 p.1.2 p.2,
          fun i l => ((ω l).2 (row a i)).2),
        fun _ => by simp only [Equiv.symm_apply_apply], fun _ => by simp only [Equiv.apply_symm_apply]⟩
    let F (ω : (V (m a) → Fin (8 * d) → Fin (r + 1) → V (u a)) × ((Fin (8 * d) × Fin (r + 1)) × ZMod (2 ^ u a) → F2))
      (y : V (m a) → F2) := (ω.1, fun i => ∑ j, ω.2 (block j, name a (ω.1 i (block j).1 (block j).2)) + y i)
    refine Eq.trans (b := law fun ω : _ × _ × (V (m a) → Fin (8 * d) → N) => F (ω.1, ω.2.1) fun i => ∑ l, ν (ω.2.2 i l))
      (law_prod_congr fun w => ?_) (Eq.trans (law_congr fun ω => ?_) (law_equiv σ _))
    · exact (law_comp_fst (fun _ => law_restrict (lay a).injective)
        fun ω : _ × (V (m a) → Fin (b + 1)) => F (w, ω.1) fun i => NoisyPredicate.nz a₀ b (ω.2 i)).trans
        (law_prod_congr fun x => law_comp_congr (law_pi_congr fun _ : V (m a) => coin) (F (w, x)))
    · refine Prod.ext (by simp [F, σ]) (funext fun i => ?_)
      simp only [F, block.sum_comp fun p => ω.2.1 (p, name a (ω.1 i p.1 p.2))]
      simp [σ, noisyParity, parity, Finset.sum_add_distrib, Fintype.sum_prod_type]
  · exact (law_bijective (Equiv.bijective (α := (Fin (8 * d) → Fin (2 ^ m a) → Fin (r + 1) → ZMod (2 ^ u a)) ×
      V (2 ^ m a)) ⟨fun y => (fun i l h => (name a).symm (y.1 l (row a i) h), fun i => y.2 (row a i)),
        fun y => (fun l i h => name a (y.1 ((row a).symm i) l h), fun i => y.2 ((row a).symm i)),
        fun _ => by simp only [Equiv.apply_symm_apply], fun _ => by simp only [Equiv.symm_apply_apply]⟩)).symm

end NoAdvice
