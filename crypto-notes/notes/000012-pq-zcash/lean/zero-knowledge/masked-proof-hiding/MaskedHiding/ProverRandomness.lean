import MaskedHiding.SourceLoops
import MaskedHiding.SeededQuantumResults
import MaskedHiding.InverseQueryLongCoins
/-! Randomness for the prover (imperfect source, salt tree) and early against built prover.  e = n δ. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

section
variable {Val Nn Sn St Wd Rc X P0 Out : Type} [LinearOrder Nn] {W Ω Msg A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Finite (A x)] [∀ x, Finite (Z x)] {m : X → ℝ} {e : ℝ} {N : ℕ}

section
variable {J : X → Type} [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)

/-- A source with state s (the past), within ε' of uniform at each attempt, adds 2 N ε'. -/
theorem wi_true_source {D σ : Type} [Finite D] [Nonempty D] {cut} (hc : Cut (D := D) I cut)
    (hH : ∀ x, (I x).HypWI (m x)) (e0 : 0 ≤ e) (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e)
    (H : Pts P0 St Wd Sn Nn → Val) (src : σ → Rq I → Law (D × σ)) (s₀ : σ) {ε' : ℝ} (h0 : 0 ≤ ε')
    (hs : ∀ s q, SD ((src s q).map Prod.fst) (unif D) ≤ ε')
    (𝒜 : Adv _ Val (Σ x, Bool → {w : W x // (I x).R w}) Rc Out) (hN : 𝒜.Reqs N) :
    let world := fun b => 𝒜.play (fun _ => H)
      (fun s q => (src s ⟨q.1, q.2 b⟩).map fun a => (seedAtt I K cut H ⟨q.1, q.2 b⟩ a.1, a.2)) s₀
    SD (world false) (world true) ≤ √(2 * (N * e)) + 2 * N * ε' := by
  intro world
  refine SD_le fun f f0 f1 => ?_
  have a : ∀ b, |(world b).E f - (WI I K H b 𝒜).E f| ≤ N * ε' := fun b =>
    play_sd H h0 (fun s q g g0 g1 => by
      have := (le_SD _ _ (fun d => g (seedAtt I K cut H ⟨q.1, q.2 b⟩ d)) (fun _ => g0 _) fun _ => g1 _).trans
        (hs s ⟨q.1, q.2 b⟩)
      simpa only [← seed_real K hc H, E_map] using this) f f0 f1 𝒜 N s₀ hN
  have b := abs_le.mp ((le_SD _ _ f f0 f1).trans (wi_true_coins I K hH e0 hn H 𝒜 hN))
  linarith [(abs_le.mp (a false)).1, (abs_le.mp (a true)).2, b.1]

end

/-- Salts from a tree generator.  e' = n |digests|² / |labels|; 256-bit digests and
896-bit labels give e' = n δ, so 2 ε.  The value rt through which calls read the trees may depend on the
statement, the key and the first message. -/
theorem wi_true_tree {B L : X → Type} {Nd : X → ℕ → Type} [∀ x, AddCommGroup (L x)]
    [∀ x, Fintype (Nd x 0)] [∀ x i, Finite (Nd x i)] [∀ x, Finite (B x)] [∀ x, Nonempty (B x)]
    [∀ x, Finite (L x)] [∀ x, Finite (V x)]
    (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (Nd x 0) (A x) (V x))
    (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (Nd x 0) (A x) (V x) (Z x) Rc)
    (hH : ∀ x, (I x).HypWI (m x)) (e0 : 0 ≤ e) (hn : ∀ x, Fintype.card (Nd x 0) * (Nat.card (Z x) * m x) ≤ e)
    (H : Pts P0 St Wd Sn Nn → Val) (G : ∀ x, Forest (Nd x) (B x) (L x) (V x) (Z x))
    (rt : ∀ x, (V x →+ A x) → Option (Msg x) → (Nd x (G x).i₀ → Z x) → Z x) (n₁ t : X → ℕ)
    (hT : ∀ x, Treed (I x) (K (fun p => H (.inl p)) x) (G x) (rt x) (n₁ x) (t x)) (hG : ∀ x, (G x).OK (t x))
    (hs : ∀ x, (I x).salt = unif (V x)) {e' : ℝ} (e1 : 0 ≤ e')
    (hn' : ∀ x, Nat.card (Nd x 0) * (Nat.card (Z x) ^ 2 / Nat.card (L x) : ℝ) ≤ e')
    (𝒜 : Adv _ Val (Σ x, Bool → {w : W x // (I x).R w}) Rc Out) (hN : 𝒜.Reqs N) :
    let world := fun b => 𝒜.play (fun _ => H) (fun _ q => prvS (I q.1) (K (fun p => H (.inl p)) q.1)
      (G q.1).gen (fun x ν => H (.inr (x, ν))) (q.2 b).1) ()
    SD (world false) (world true) ≤ √(2 * (N * e)) + √(2 * (N * e')) := by
  intro world
  refine SD_le fun f f0 f1 => ?_
  have a : ∀ b, |(world b).E f - (WI I K H b 𝒜).E f| ≤ √(N * e' / 2) := fun b => by
    refine DV.pinsker (Adv.play_dv _ e1 (fun _ q => ?_) 𝒜 N () hN) f f0 f1
    exact ((hT q.1).dv (hG _) (hs _) _ (q.2 b).1).mono (hn' _)
  have b := abs_le.mp ((le_SD _ _ f f0 f1).trans (wi_true_coins I K hH e0 hn H 𝒜 hN))
  linarith [(abs_le.mp (a false)).1, (abs_le.mp (a true)).2, b.1, two_sqrt (N * e')]
end

/-- non-vacuity of Treed: any protocol that opens once, with hashing that reads the value rt and the paths -/
theorem example_treed {W Ω Msg Val Nn Sn St A V Z B L : Type} {Nd : ℕ → Type} [AddCommGroup A]
    [AddCommGroup V] [AddCommGroup L] [LinearOrder Nn] [Fintype (Nd 0)] (I : Iop W Ω Msg Val Nn Sn St (Nd 0) A V)
    (G : Forest Nd B L V Z) (h init rt) (n₁ t) (few : ∀ w ω cs, (I.opened ((I.P w).view ω cs)).card ≤ t)
    (once : ∀ w ω c cs, n₁ ≤ cs.length → I.opened ((I.P w).view ω (c :: cs)) = I.opened ((I.P w).view ω cs)) :
    Treed I ⟨h, init, fun T d ms o => (T, rootOf G (rt T ms.getLast?) d, ms,
        if ms.length ≤ n₁ then none else some (o, sides G d (I.opened ms))),
      fun r => (r.1, rootOf G (rt r.1 r.2.2.1.getLast?) r.2.1, sides G r.2.1 (I.opened r.2.2.1), r.2.2)⟩ G rt n₁ t :=
  ⟨few, once, fun _ _ _ _ _ _ l e => by simp only [e, if_pos l], fun _ _ _ _ _ e e' => by simp [e, e']⟩

theorem loop_len {τ An : Type} (F : τ → List An → τ × Option An) (ok) : ∀ k t as,
    (loop F ok k t as).2.2 ≠ none → (loop F ok k t as).2.1.length < as.length + k
  | 0, _, _ => fun h => (h rfl).elim
  | k + 1, t, as => by
    simp only [loop]
    rcases (F t as).2 with _ | a
    · simp
    simp only [Option.elim_some]
    split_ifs
    · intro h; have := loop_len F ok k _ _ h; simp at this; omega
    · simp

/-- Early and built prover discard the same attempts and release the same bytes, over any number k of
attempts, unless the built one hangs.  F i answers the steps of attempt i. -/
theorem early_built {τ An : Type} (F : ℕ → τ → List An → τ × Option An) (ok : List An → Prop) (n : ℕ) (t : τ) :
    (∀ i, ¬ Hangs (F i) n t → earlyAtt (F i) ok n t = lateAtt (F i) ok n t) ∧
    ∀ k, (∀ i < k, (∀ j < i, lateAtt (F j) ok n t = none) → ¬ Hangs (F i) n t) →
      retryF (fun i => earlyAtt (F i) ok n t) k 0 = retryF (fun i => lateAtt (F i) ok n t) k 0 := by
  have a : ∀ i, ¬ Hangs (F i) n t → earlyAtt (F i) ok n t = lateAtt (F i) ok n t := fun i h => by
    replace h := not_not.mp h
    have := (early_late (F i) ok n t [] (by simpa using h)).2
    simp only [List.length_nil, List.length_pos_iff] at this
    simp only [earlyAtt, lateAtt]
    by_cases c : ∀ l, l <:+ (loop (F i) (fun _ => True) n t []).2.1 → l ≠ [] → ok l
    · rw [if_pos c, this.1 c, if_pos h]
    · rw [if_neg c, if_neg (by have := loop_len _ _ _ _ _ (this.2 c); simp at this; omega)]
  refine ⟨a, fun k h => ?_⟩
  suffices ∀ k' b, b + k' = k → (∀ j < b, lateAtt (F j) ok n t = none) → retryF _ k' b = retryF _ k' b from
    this k 0 (by simp) (by simp)
  intro k'
  induction k' with
  | zero => exact fun _ _ _ => rfl
  | succ k' ih =>
    intro b e p
    simp only [retryF, a b (h b (by omega) p)]
    cases y : lateAtt (F b) ok n t with
    | some r => rfl
    | none => exact ih _ (by omega) fun j l => (Nat.lt_succ_iff_lt_or_eq.mp l).elim (p j) fun e => e ▸ y
end MaskedHiding.HidingStatements
