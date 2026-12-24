import BlockCiphers.SumsOfProducts.NormalForm.ForeheadLemmaForGates
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange

/-! The induction step of the deep forehead lemma is proved at a prime scale (`exists_splits_tuples`). Tuples of
blocks name the players, and tuples of teams name the words to be split. After the split and exchange steps, the
forehead lemma for gates is applied per level and team, and the splittings are multiplied. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- Recombination: apply the forehead lemma once per level `i` and team `g`, and multiply the resulting
splittings. -/
theorem exists_recombine (A d : ℕ) : ∃ c A' t₀ : ℕ, ∀ (D j : ℕ) (I : Type) [Coded I] [Fintype I] [DecidableEq I]
    ⦃α : Type u⦄ (e : α → Unif.Tree) (Ω X G W ι Ans : α → Type) [∀ a, Coded (Ω a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
    [∀ a, Coded (G a)] [∀ a, Fintype (G a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (ι a)]
    [∀ a, Fintype (ι a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (t lam m : α → ℕ) (ans : ∀ a, Ans a → Ω a → F2)
    (V : ∀ a, Submodule F2 (Ω a → F2)) (U : I → ∀ a, G a → X a → Submodule F2 (Ω a → F2)) (T : I → ∀ a, W a → G a)
    (u : I → ∀ a, W a → ι a → Ω a → F2),
    Listed e X → Listed e G → Listed e W → Listed e ι → PTime e t → PTime e lam →
    (Budget e fun a => lam a * t a) → (∀ i, PTime (ext e W) fun p => T i p.1 p.2) →
    (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (X a) ∧ 1 ≤ lam a ∧ lam a ≤ t a ^ A ∧ Fintype.card (W a) ≤ t a ^ A ∧
      Fintype.card (ι a) ≤ lam a) →
    (∀ i, USeenByMost D j d (ext e fun a => W a × ι a) (fun p => m p.1) (fun p => t p.1 ^ A) (fun p => ans p.1)
      (fun p => V p.1) (fun p => U i p.1 (T i p.1 p.2.1)) fun p => u i p.1 p.2.1 p.2.2) →
    ∃ (Ψ : ∀ a, I × G a × Fin (lam a * t a) → Ω a → F2) (Y : ∀ a, W a → I → X a → Fin (lam a * t a) → Ω a → F2),
      UXC D (j + 1) (ext e fun a => I × G a × Fin (lam a * t a)) (fun p => c * m p.1) (fun p => t p.1 ^ A')
        (fun p => ans p.1) (fun p => V p.1) (fun p => Ψ p.1 p.2) ∧
      UXC D (j + 1) (ext e fun a => W a × I × X a × Fin (lam a * t a)) (fun p => c * m p.1) (fun p => t p.1 ^ A')
        (fun p => ans p.1) (fun p => U p.2.2.1 p.1 (T p.2.2.1 p.1 p.2.1) p.2.2.2.1)
        (fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
      USplits (ext e W) (fun p => Ψ p.1) (fun p (x : I × ι p.1) => u x.1 p.1 p.2 x.2)
        fun p (v : I → X p.1) (x : I × Fin (lam p.1 * t p.1)) => Y p.1 p.2 x.1 (v x.1) x.2 := by
  classical
  obtain ⟨c, A', t₀, H⟩ := exists_forehead_gates.{u} A d
  refine ⟨c, A', t₀, fun D j I _ _ _ α e Ω X G W ι Ans _ _ _ _ _ _ _ _ _ _ _ t lam m ans V U T u hX hG hW hι ht hlam
    bd hT hle hu => ?_⟩
  have h (i : I) := H D j (ext e G) (fun x => Ω x.1) (fun x => X x.1) (fun x => {ω : W x.1 // T i x.1 ω = x.2})
    (fun x => ι x.1) (fun x => Ans x.1) (fun x => t x.1) (fun x => lam x.1) (fun x => m x.1) (fun x => ans x.1)
    (fun x => V x.1) (fun x => U i x.1 x.2) (fun x ω => u i x.1 ω.1) hX⟪Sigma.fst⟫ (by have := hT i; ptime)
    hι⟪Sigma.fst⟫ ht.weaken hlam.weaken bd⟪Sigma.fst⟫
    (fun x => let ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hle x.1
      ⟨h₁, h₂, h₃, h₄, (Fintype.card_subtype_le _).trans h₅, h₆⟩)
    (.mono (hu i)⟪fun y => ⟨y.1.1, y.2.1.1, y.2.2⟩⟫ le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      fun y x => (congrArg (U i _ · x) y.2.1.2).le)
  choose Ψ Y hΨ hY hsplit using h
  let own (i : I) (a : α) (ω : W a) : {ω' : W a // T i a ω' = T i a ω} := ⟨ω, rfl⟩
  have hown (i : I) : PTime (ext e W) fun p => own i p.1 p.2 := PTime.var
  refine ⟨fun a y => Ψ y.1 ⟨a, y.2.1⟩ y.2.2, fun a ω i => Y i ⟨a, T i a ω⟩ (own i a ω), ?_, ?_, ?_⟩
  · exact UXC.constCases (i := fun p : Σ a, I × G a × Fin (lam a * t a) => p.2.1) (U := fun _ p => V p.1)
      (f := fun i p => Ψ i ⟨p.1, p.2.2.1⟩ p.2.2.2) (fun i => (hΨ i)⟪fun p => ⟨⟨p.1, p.2.2.1⟩, p.2.2.2⟩⟫) (by ptime)
  · refine UXC.constCases (i := fun p : Σ a, W a × I × X a × Fin (lam a * t a) => p.2.2.1)
      (U := fun i p => U i p.1 (T i p.1 p.2.1) p.2.2.2.1)
      (f := fun i p => Y i ⟨p.1, T i p.1 p.2.1⟩ (own i p.1 p.2.1) p.2.2.2.1 p.2.2.2.2) (fun i => ?_) (by ptime)
    have := hT i
    have := hown i
    exact (hY i)⟪fun p => ⟨⟨p.1, T i p.1 p.2.1⟩, own i p.1 p.2.1, p.2.2.2⟩⟫
  · refine USplits.pi (e := ext e W) (K := fun p => X p.1) (κ := fun p => Fin (lam p.1 * t p.1))
      (w := fun p i => u i p.1 p.2) (Y := fun p i => Y i ⟨p.1, T i p.1 p.2⟩ (own i p.1 p.2))
      ?_ hι⟪Sigma.fst⟫ ?_ ?_
    · ptime
    · ptime
    refine USplits.constCases (ans := fun p y => Ψ y.1 ⟨p.1.1, y.2.1⟩ y.2.2)
      (Ans := fun p => I × G p.1.1 × Fin (lam p.1.1 * t p.1.1)) (i := fun p : Σ _ : Σ a, W a, I => p.2)
      (K := fun p => X p.1.1) (κ := fun p => Fin (lam p.1.1 * t p.1.1)) (w := fun i p => u i p.1.1 p.1.2)
      (Y := fun i p => Y i ⟨p.1.1, T i p.1.1 p.1.2⟩ (own i p.1.1 p.1.2)) (fun i => ?_) .var
    have := hT i
    have := hown i
    exact .of_knows (hsplit i)⟪fun p => ⟨⟨p.1.1, T i p.1.1 p.1.2⟩, own i p.1.1 p.1.2⟩⟫
      (.of_map (by ptime) (ρ := fun p k => (i, T i p.1.1 p.1.2, k)) (by ptime) fun _ _ => rfl) (.inr (by ptime))

/-- The induction step for a prime scale `p`. The players cover the `d`-tuples of blocks, and `d`-tuples of
teams serve as names for the words. -/
theorem exists_splits_tuples {j : ℕ} (hj : USplitPieces.{u} j) (d A Δ D : ℕ) :
    ∃ A' D' p₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At K W ι Ans : α → Type) [∀ a, Coded (At a)]
    [∀ a, Fintype (At a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)]
    [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (p m m' : α → ℕ)
    [∀ a, Fact (p a).Prime] (U : ∀ a, K a → Submodule F2 ((At a → F2) → F2)) (V : ∀ a, Submodule F2 ((At a → F2) → F2))
    (ans : ∀ a, Ans a → (At a → F2) → F2),
    UWindow e Δ U V → Listed e W → Listed e ι → Listed e Ans → PTime e p → PTime e m → PTime e m' → Budget e m' →
    (∀ a, p₀ ≤ p a ∧ p a ^ ((d + 1) * d) ≤ Fintype.card (K a) ∧ Δ < Fintype.card (K a) ∧
      Fintype.card (W a) ≤ p a ^ (d * d * d) ∧ 1 ≤ m a ∧ m a ≤ p a ^ A ∧ Fintype.card (ι a) ≤ m a ∧
      Fintype.card (At a) ≤ 2 ^ m a ∧ m a * p a ^ (2 * (d * d) + 2 * d + 3) ≤ m' a) →
    ∀ Γ : ∀ a, W a → ι a → (At a → F2) → F2,
    UXC D (j + 1) (ext e fun a => W a × ι a) (fun x => m x.1) (fun x => p x.1 ^ A) (fun x => ans x.1)
      (fun x => V x.1) (fun x => Γ x.1 x.2.1 x.2.2) →
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' (j + 1) e m' (fun a => p a ^ A') m' (fun a (_ : Unit) => V a) ans q ∧
      ∃ Y : ∀ a, W a → K a → Fin (m' a) → (At a → F2) → F2,
        UXC D' (j + 1) (ext e fun a => W a × K a × Fin (m' a)) (fun x => m' x.1) (fun x => p x.1 ^ A')
          (fun x => Sum.elim (ans x.1) (q x.1)) (fun x => U x.1 x.2.2.1) (fun x => Y x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
        USplits (ext e W) (fun x => Sum.elim (ans x.1) (q x.1)) (fun x => Γ x.1 x.2) fun x => Y x.1 x.2 := by
  classical
  obtain ⟨A₁, D', p₁, H₁⟩ := exists_exchange hj d d A (Δ * 1) D
  obtain ⟨c, A₂, p₂, H₂⟩ := exists_recombine.{u} (d * d * d + A + A₁) d
  refine ⟨A₁ + A₂, D', p₁ + p₂ + c + d, fun α e At K W ι Ans _ _ _ _ _ _ _ _ _ _ p m m' _ U V ans hw hW hι hA hp hm hm'
    bd hle Γ hΓ => ?_⟩
  choose hp₀ hK hΔ hWp hm1 hmA hιm hAt hmm using hle
  have hp2 (a : α) : 2 ≤ p a := (Fact.out : (p a).Prime).two_le
  have hp1 (a : α) : 1 ≤ p a := one_le_two.trans (hp2 a)
  have hpow (a : α) {k l : ℕ} (h : k ≤ l) : p a ^ k ≤ p a ^ l := Nat.pow_le_pow_right (hp1 a) h
  have hsize (a : α) {k l : ℕ} (hk : k ≤ p a) (hl : l ≤ 2 * (d * d) + 2 * d + 2) : k * (m a * p a ^ l) ≤ m' a :=
    mul_mul_pow_le (hp1 a) (hmm a) hk hl
  have hd : (d + 1) * d = d * d + d := by ring
  have hfan : (d + 1) * d ≤ 2 * (d * d) + 2 * d + 2 := by omega
  have hm₁ (a : α) : m a * p a ^ ((d + 1) * d) ≤ m' a := by simpa using hsize a (k := 1) (hp1 a) hfan
  have hm₂ (a : α) : c * (m a * p a ^ ((d + 1) * d)) ≤ m' a := hsize a (by have := hp₀ a; omega) hfan
  have hm₃ (a : α) {k : ℕ} (hk : k ≤ p a) : k * (m a * p a) ≤ m' a := by simpa using hsize a (l := 1) hk (by omega)
  have hdp (a : α) : d ≤ p a := by have := hp₀ a; omega
  have hA₁ (a : α) : p a ^ A₁ ≤ p a ^ (A₁ + A₂) := hpow a (by omega)
  have hA₂ (a : α) : p a ^ A₂ ≤ p a ^ (A₁ + A₂) := hpow a (by omega)
  have hteam := listed_team hp d
  -- naming the players and the words
  obtain ⟨σ, π, hσ, hπ, inv⟩ := ((listed_block hp d).piConst (Fin d)).exists_retraction hw.players fun a => by
    simpa [← pow_succ', ← pow_mul] using hK a
  obtain ⟨T, hT⟩ := hW.exists_embedding (hteam.piConst (Fin d)) fun a => by simpa [← pow_mul] using hWp a
  replace hT := hT.unlam
  -- what the blocks hold
  have hB (i : Fin d) := hw.superPlayers (d := 1) (fun a => by simpa using hΔ a) (listed_block hp d)
    (fun a b => {v | π a v i = b}) (by simp only [Set.mem_ofPred_eq]; ptime) fun a v => by simp
  -- the split and exchange steps
  have inj (a : α) : Function.Injective fun x : W a × ι a => (T a x.1, x.2) :=
    (T a).injective.prodMap Function.injective_id
  have hΓ' := UXC.extend (w := fun a x => Γ a x.1 x.2) (s := fun a => p a ^ A) (by ptime) inj hΓ
  obtain ⟨New, _, _, q, hask, u, hu, hdet⟩ := H₁ e At ι Ans p m _ V ans hB hι hA hp hm (bd.mono hm₁)
    (fun a => ⟨by have := hp₀ a; omega, hm1 a, hmA a, hιm a, hAt a⟩)
    (fun a τ i => Function.extend (fun x : W a × ι a => (T a x.1, x.2)) (fun x => Γ a x.1 x.2) 0 (τ, i)) hΓ'
  have hA' := hA.sum hask.listed
  -- the recombination step
  obtain ⟨Ψ, Y, hΨ, hY, hsplit⟩ := H₂ D' j (Fin d) e _ (fun a => ZMod (p a)) (fun a => Team d (p a)) W ι _ p m
    (fun a => m a * p a ^ ((d + 1) * d)) (fun a => Sum.elim (ans a) (q a)) V
    (fun i a g x => V a ⊓ ⨅ v ∈ {v | π a v i = g.block x}, U a v) (fun i a ω => T a ω i) (fun i a ω => u i a (T a ω))
    (.zmod hp) hteam hW hι hp hm (bd.mono fun a => by simpa using hm₃ a (hp1 a)) (fun i => by ptime)
    (fun a => ⟨by have := hp₀ a; omega, (ZMod.card _).ge, hm1 a, (hmA a).trans (hpow a (by omega)),
      (hWp a).trans (hpow a (by omega)), hιm a⟩)
    fun i => .mono (hu i)⟪fun y => ⟨y.1, T y.1 y.2.1, y.2.2⟩⟫ le_rfl (fun _ => le_rfl) (fun _ => hpow _ (by omega))
      fun _ _ => le_rfl
  have hN : Listed e fun a => Fin d × Team d (p a) × Fin (m a * p a) := by ptime
  have hk := UKnows.assoc (w := ans) (w' := q) (w'' := Ψ) hA hask.listed hN
  have hk₁ := hk.trans (.inl hA')
  -- a player announces the parts of those levels where the player's block lies in the team of the word
  let Y₀ (x : Σ a, W a × K a) (y : Fin d × Fin (m x.1 * p x.1)) : (At x.1 → F2) → F2 :=
    if _ : π x.1 x.2.2 y.1 = (T x.1 x.2.1 y.1).block (π x.1 x.2.2 y.1).1 then Y x.1 x.2.1 y.1 (π x.1 x.2.2 y.1).1 y.2
    else 0
  have hY₀ : UXC D' (j + 1) (ext (ext e fun a => W a × K a) fun x => Fin d × Fin (m x.1 * p x.1))
      (fun y => m' y.1.1) (fun y => p y.1.1 ^ (A₁ + A₂)) (fun y => Sum.elim (ans y.1.1) (q y.1.1))
      (fun y => U y.1.1 y.1.2.2) fun y => Y₀ y.1 y.2 :=
    .dite (by ptime) (.mono hY⟪fun y => ⟨y.1.1.1, y.1.1.2.1, y.1.2.1, (π _ y.1.1.2.2 y.1.2.1).1, y.1.2.2⟩⟫ le_rfl
      (fun _ => hm₂ _) (fun _ => hA₂ _) fun y => inf_le_right.trans (iInf₂_le y.1.1.2.2 y.2)) .zero
  obtain ⟨φ, hφ⟩ := Listed.exists_embedding (ι := fun a => Fin d × Fin (m a * p a)) (by ptime) (.fin hm')
    fun a => by simpa using hm₃ a (hdp a)
  refine ⟨_, inferInstance, inferInstance, fun a => Sum.elim (q a) (Ψ a), ?_,
    fun a ω v => Function.extend (φ a) (Y₀ ⟨a, ω, v⟩) 0, ?_, ?_⟩
  · refine ((hask.mono le_rfl hm₁ hA₁
      fun a => Nat.mul_le_mul_left _ (hpow a (l := 2 * (d * d) + 2 * d + 2) (by omega))).trans hA
      (.batch (n := fun a => m a * p a ^ (2 * (d * d) + 2 * d + 2)) hA' hN (fun a => ?_) (win := fun _ _ => ())
        (.const _) (hΨ.mono le_rfl (fun _ => hm₂ _) (fun _ => hA₂ _) fun _ => le_rfl))).mono_count
      fun a => (Nat.two_mul _).ge.trans (hsize a (hp2 a) le_rfl)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Team.card_eq]
    calc _ ≤ p a * (p a ^ (d * d) * (m a * p a)) := Nat.mul_le_mul_right _ (hdp a)
      _ = m a * p a ^ (d * d + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hpow a (by omega))
  · have hY' := UXC.extend (e := ext e fun a => W a × K a) (m := fun x => m' x.1) (s := fun x => p x.1 ^ (A₁ + A₂))
      (ans := fun x => Sum.elim (ans x.1) (q x.1)) (U := fun x => U x.1 x.2.2) (w := Y₀) hφ.weaken
      (fun x => (φ x.1).injective) hY₀
    exact .of_knows hY'⟪fun y => ⟨⟨y.1, y.2.1, y.2.2.1⟩, y.2.2.2⟩⟫ hk₁⟪Sigma.fst⟫
  · refine hsplit.mono (by ptime) ((Listed.zmod hp).piConst _)⟪Sigma.fst⟫
      ((bd.two_pow (k := fun a => Fintype.card (Fin d × ι a)) fun a => ?_).pull _ ptree_ext)
      (hk.trans (.inr hN))⟪Sigma.fst⟫ ⟨hι⟪Sigma.fst⟫, ?_⟩
      (ρ := fun x y => σ x.1 fun i => (T x.1 x.2 i).block (y i)) (by ptime)
      (.of_map (by ptime) (ρ := fun x y => .inr (φ x.1.1 y)) (by have := hφ.unlam; ptime) fun x y => ?_)
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ ((hιm a).trans (Nat.le_mul_of_pos_right _ (hp1 a)))).trans (hm₃ a (hdp a))
    · refine .congr (.add (UDet.inl (.of_knows hdet⟪fun y => ⟨y.1.1, T y.1.1 y.1.2, y.2⟩⟫ hk₁⟪fun y => y.1.1⟫))
        (.sum (T := fun _ => Finset.univ) (f := fun y i => u i y.1.1 (T y.1.1 y.1.2) y.2) (by ptime) ?_)) fun y => ?_
      · exact .congr (.entry (i := fun y => .inr (y.2, y.1.2)) (by ptime)) fun _ => rfl
      · rw [add_add_cancel_right]
        exact ((inj _).extend_apply (fun x => Γ _ x.1 x.2) 0 (y.1.2, y.2)).symm
    · simp only [Sum.elim_inr, (φ _).injective.extend_apply, Y₀, inv, Team.block, dite_true]

end Pke.UNormalForm
