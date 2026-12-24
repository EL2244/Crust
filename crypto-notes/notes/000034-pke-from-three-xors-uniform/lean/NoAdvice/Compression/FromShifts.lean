import NoAdvice.Compression.NoiseSystem
import ThreeXors.Compression.NoiseSystem.SecureSystemFromInvariance

/-! # A secure noise system from invariance under shifts

The construction is that of Three XORs. It uses six systems of thin spaces: four for the two noises and their mirror
images, and two for the coins. All six are computed before anything is assumed to be secure. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice.Compression
open Finset Pke Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Time Unif
  Pke.IndependentFactors.Noise

variable {α : Type} {e : α → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {w : ∀ a, World (Nd a) (C a) (X a)} {L₀ r u i j l P p m : α → ℕ}

/-- Every computed pair of systems of thin spaces, with the given numbers of levels, legs and helpers, has a seed of at
most P tables. Their spaces are computed, and invariance under shifts holds in every context that is `Good`. -/
def HasShifts (e : α → Unif.Tree) (w : ∀ a, World (Nd a) (C a) (X a)) (L₀ nLeg nH P : α → ℕ)
    (Good : ∀ ⦃γ : Type⦄ [HasInput γ], (γ → Unif.Tree) → (γ → α) → Prop) : Prop :=
  ∀ N : Bool → ∀ a, Sys (w a), (∀ c, USys e (N c)) →
    (∀ c a, (N c a).me = c ∧ (N c a).L₀ = L₀ a ∧ (N c a).nLeg = nLeg a ∧ (N c a).nH = fun _ => nH a) → ∀ c,
    ∃ (ι : α → Type) (_ : ∀ a, Fintype (ι a)) (_ : ∀ a, Coded (ι a)) (V : ∀ a, ι a → Keys.Sub (X a)),
      Listed e ι ∧ USpan (ext e ι) (fun q => V q.1 q.2) ∧ (∀ a, Fintype.card (ι a) ≤ P a) ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) → Good e' ψ →
        SecureShifts e' (fun x => V (ψ x)) (fun x => (N (!c) (ψ x)).chart) (fun x => (N c (ψ x)).chart) none

/-- A pair A, B of systems of thin spaces gives coins, which are secure wherever the pair is invariant under shifts. -/
theorem exists_coins_of_sys {t : ∀ a, Extras (w a).ground} (ht : UExtras e t)
    {L : ∀ a, Palette (w a).p (Nd a) (C a)} {H : ∀ a, HelperCodes (C a) (L a).Chain}
    (co : ∀ a c v, (L a).Chain c v → (t a).Co v) {A B : ∀ a, Sys ((w a).recode (L a) (H a))} (hA : USys e A)
    (other : ∀ a, (B a).me = !(A a).me) (rows : ∀ a, {.lit (.plain true (t a).row)} ∈ (A a).PP)
    (points : PBound e fun a => 2 ^ Fintype.card (X a))
    (small : ∀ a, ((w a).recode (L a) (H a)).Small (A a).L₀ (r a) (u a)) (hi : ∀ a, (A a).nLeg ≤ (2 ^ u a) ^ i a)
    (hj : ∀ a b, (A a).nH b ≤ (2 ^ u a) ^ j a) (hl : ∀ a, (2 ^ u a) ^ (17 * (w a).Q (r a) + i a + j a) ≤ 2 ^ l a)
    (meets : ∀ a, (w a).σ.Meets (w a).ground.κ (10 * l a)) {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)]
    {V : ∀ a, ι a → Keys.Sub (X a)} (hι : Listed e ι) (hV : USpan (ext e ι) fun q => V q.1 q.2)
    (hp : ∀ a, Fintype.card (ι a ⊕ Frame ⊕ (A a).chart.Lane) ≤ p a) (hpl : ∀ a, p a ≤ 2 ^ l a) :
    ∃ (n : α → ℕ) (Γ : ∀ a, CoinMaps ((w a).ground.spanOf ((t a).words 0))
        (ι a ⊕ Frame ⊕ (A a).chart.Lane → Table (X a)) (Fin (n a) → F2)) (_ : ∀ a, Coded (Γ a).Pr),
      UCoinMaps e Γ (fun a => 2 ^ l a) ∧ (∀ a, 10 * l a ≤ #(Γ a).rows ∧
      2 ^ #(Γ a).rows * (n a + 1) * 2 ^ (10 * l a) ≤ 2 ^ (Fintype.card (X a) + 2 * l a) ∧
      Fintype.card (Γ a).Pr ≤ p a ∧ (∀ x, 1 / 2 ^ p a ≤ (unifOn (Γ a).seeds).pr fun k => (Γ a).sel k x = 1) ∧
      HasCirc (Γ a).sel (2 ^ Fintype.card (X a) * p a)) ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        SecureShifts e' (fun x => V (ψ x)) (fun x => (A (ψ x)).chart) (fun x => (B (ψ x)).chart) none →
        SecureCoins e' fun x => Γ (ψ x) := by
  have hX := hA.world.sys.points
  have lanes {s : ∀ q : Σ a, (A a).chart.Lane, Spc (w q.1).p} (hs : PTime (ext e _) s) :=
    (hA.pull _ ptree_ext).spanned (fun q => small q.1) (fun q => hi q.1) (fun q => hj q.1) (fun q => hl q.1) hs
  obtain ⟨n, Γ, _, computed, h, secure⟩ := exists_coins V _ (fun a => (B a).chart) hX points hι hA.chart ht.rows hV
    (fun g => ((hA.spanned small hi hj hl (z := fun _ => .M g) (by ptime)).uSpan hX points).congr
      fun a => Sys.chart_M (other a) g)
    ((lanes (s := fun q => .B (q.2.1.1, q.2.2)) (by ptime)).uSpan (hX.pull _ ptree_ext) (points.pull _ ptree_ext))
    (fun a => (A a).pointed) (fun a => (B a).pointed.H_eq) (fun a => (t a).Bl_rows_le_P (rows a))
    (fun a => ((t a).Bl_compl_rows_le (meets a)).1) (fun a => ((t a).Bl_rows_le (meets a)).1)
    ((hA.spanned small hi hj hl Spc.ptime_S).mono (fun _ => le_rfl)
      fun a _ => (t a).Bl_window_le (meets a) (co a) (.inl rfl))
    ((lanes (s := fun q => .L (q.2.1.1, q.2.2)) (by ptime)).mono (fun _ => le_rfl)
      fun q _ => (t q.1).Bl_window_le (meets q.1) (co q.1) (.inr ⟨_, rfl⟩))
  refine ⟨n, Γ, _, computed, fun a => ?_, secure⟩
  obtain ⟨eq, products, short, sel, selected⟩ := h a
  have tables := hp a
  have planes := planes_le tables
  have := hpl a
  exact ⟨eq ▸ ((t a).Bl_rows_le (meets a)).2, eq ▸ rows_short short ((t a).Bl_compl_rows_le (meets a)).2 (by omega),
    by omega, fun x => le_trans (by gcongr; exact one_le_two) (selected x), sel.mono (by gcongr)⟩

/-- **The noise system.** If invariance under shifts holds for two sets of codes, one for the noises and one for the
coins, then there is a computed noise system that compresses by the factor 2^l and is secure in the same contexts. -/
theorem exists_system_of_shifts {t : ∀ a, Extras (w a).ground} (ht : UExtras e t) (hw : UWorld e w)
    {L : ∀ a, Palette (w a).p (Nd a) (C a)} {H : ∀ a, HelperCodes (C a) (L a).Chain}
    (hw' : UWorld e fun a => (w a).recode (L a) (H a)) (co : ∀ a c v, (L a).Chain c v → (t a).Co v)
    (row : ∀ a, (H a).own (.inr (.inl (t a).row)) = none) (ids : ∀ a, (L a).nI = (w a).L.nI)
    (points : PBound e fun a => 2 ^ Fintype.card (X a)) (hL₀ : PTime e L₀) (hi : PTime e fun a => (2 ^ u a) ^ i a)
    (hj : PTime e fun a => (2 ^ u a) ^ j a) (words : Listed e fun a => (C a).Area → (C a).Chunk)
    {Good} (shift : HasShifts e w L₀ (fun a => (2 ^ u a) ^ i a) (fun a => (2 ^ u a) ^ j a) P Good)
    (shift' : HasShifts e (fun a => (w a).recode (L a) (H a)) L₀ (fun a => (2 ^ u a) ^ i a) (fun a => (2 ^ u a) ^ j a)
      P Good)
    (small : ∀ a, (w a).Small (L₀ a) (r a) (u a)) (hl : ∀ a, (2 ^ u a) ^ (17 * (w a).Q (r a) + i a + j a) ≤ 2 ^ l a)
    (names : ∀ a, (2 ^ u a) ^ (17 * (w a).Q (r a) + i a + j a) ≤ Nat.card ((C a).Area → (C a).Chunk))
    (meets : ∀ a, (w a).σ.Meets (w a).ground.κ (10 * l a))
    (dim : ∀ a, Module.finrank F2 (w a).ground.U * 2 ^ (9 * l a) ≤ 2 ^ Fintype.card (X a))
    (hp : ∀ a, 4 * P a + 57 + 2 * planeBound (w a).p (L₀ a) (w a).L.nI ≤ p a)
    (hpm : ∀ a, p a ≤ 2 ^ m a) (hml : ∀ a, m a + 6 ≤ l a) :
    ∃ (d σ Z : α → ℕ) (B : ∀ a, BlockSystem (X a) (p a) (d a) (σ a) (Z a)) (_ : ∀ a, BlockCodes (B a)),
      UBlockSystem e B ∧ (∀ a, 0 < σ a ∧ σ a * d a * 2 ^ l a ≤ 2 ^ Fintype.card (X a)) ∧
        ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) → Good e' ψ →
          SecureSystem e' fun x => B (ψ x) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have wide (a) := (meets a .all ∅ (by simp) (by simp)).trans (card_le_univ _)
  have hH : PTime e fun a (_ : Bool) => (2 ^ u a) ^ j a := .pi_const fun _ => hj
  -- The four systems for the two noises.
  choose N hN base levels legs helpers using fun (k : Fin 2) c => (ht.base (.const k) c).exists_sys hw hL₀ hi hH words
    small (fun _ => le_rfl) (fun _ _ => le_rfl) names
  have me (k c a) : (N k c a).me = c := (congrArg Base.me (base k c a)).trans ((t a).base_me k c)
  choose ι _ _ V hι hV few shifts using fun q : Fin 2 × Bool => shift (N q.1) (hN q.1)
    (fun c a => ⟨me .., levels .., legs .., helpers ..⟩) q.2
  -- The two systems for the coins.
  have small' (a) : ((w a).recode (L a) (H a)).Small (L₀ a) (r a) (u a) :=
    ⟨(small a).codes, (small a).nodes, (small a).consts, ids a ▸ (small a).planes⟩
  choose N' hN' base' levels' legs' helpers' using fun c : Bool => (hw'.ground.coinBase ht.row
    (fun a => ⟨fun c h => (t a).not_co_row (co a c _ h), row a⟩) (fun a => le_trans (by omega) (t a).le_nP)
      (.const c)).exists_sys hw' hL₀ hi hH words small' (fun _ => le_rfl) (fun _ _ => le_rfl) names
  have me' (c a) : (N' c a).me = c := congrArg Base.me (base' c a)
  obtain ⟨ι', _, _, V', hι', hV', few', shifts'⟩ :=
    shift' N' hN' (fun c a => ⟨me' .., levels' .., legs' .., helpers' ..⟩) true
  have tables (a) : Fintype.card (ι' a ⊕ Frame ⊕ (N' false a).chart.Lane) ≤ p a := by
    have : _ ≤ planeBound (w a).p (L₀ a) (w a).L.nI :=
      (N' false a).card_chart_plane_le.trans_eq (congrArg₂ (planeBound _) (levels' false a) (ids a))
    have := hp a
    have := few' a
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod (N' false a).chart.Plane, Fintype.card_bool, card_frame]
    omega
  obtain ⟨n, Γ, _, hΓ, coins, random⟩ := exists_coins_of_sys ht co (hN' false) (B := N' true)
    (fun a => by rw [me', me']; rfl) (fun a => by rw [base']; rfl) points (fun a => levels' false a ▸ small' a)
    (fun a => (legs' _ a).le) (fun a b => (congrFun (helpers' _ a) b).le) hl meets hι' hV' tables
    fun a => (hpm a).trans (pow (by have := hml a; omega))
  have seeds (a) : Fintype.card (Σ q, ι q a) ≤ p a := by
    have := hp a
    rw [Fintype.card_sigma]
    exact (sum_le_card_nsmul _ _ _ fun q _ => few q a).trans (by simp; omega)
  -- The four systems form a computed layout.
  let Λ (a) := (t a).layout (fun k c => N k c a) (fun k c => base k c a) (fun k c => levels k c a) (small a)
    (fun k c => (legs k c a).le) (fun k c b => (congrFun (helpers k c a) b).le) (hl a) (meets a) (dim a)
    (p := p a) (by have := hp a; omega)
  let _ (a k) : Coded ((Λ a).A k).Plane := (inferInstance : Coded (N k false a).Planes)
  let _ (a k) : Coded ((Λ a).B k).Plane := (inferInstance : Coded (N k true a).Planes)
  have draws (k c) := (hN k c).spanned_chart (hN k !c) (fun a => by rw [me, me]) (fun a => levels k c a ▸ small a)
    (fun a => (legs k c a).le) (fun a b => (congrFun (helpers k c a) b).le) (fun a => levels k (!c) a ▸ small a)
    (fun a => (legs k _ a).le) (fun a b => (congrFun (helpers k _ a) b).le) hl meets
  have feasible (a θ) (hθ : (w a).ground.Terminals true 2 θ) : (w a).ground.Feasible θ :=
    Extras.feasible_of_word (Extras.mem_words_of_terminals (t := t a) hθ le_rfl) (by omega)
  have hΛ : ULayout e Λ := by
    obtain ⟨p₀, hp₀⟩ := hw.consts
    obtain ⟨n, hn⟩ := hw.nP
    exact ⟨hw.sys.points, points, fun k => (hN k false).chart, fun k => (hN k true).chart, (draws · false),
      (draws · true), ht.ground.markSpace 2 (fun a => ((small a).feasible.of_imp (feasible a)).le.trans
        ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)).trans (hl a)))
        fun a θ hθ => (feasible a θ hθ).thick_meet.le_card (meets a),
      ht.ground.U points (k := n + 2 * p₀.nB + 24 + 2 * p₀.n₀) fun a => by rw [← hn a, ← congrFun hp₀ a]; rfl⟩
  have cofactors (k) := ((hN k false).spanned (fun a => levels k false a ▸ small a) (fun a => (legs k _ a).le)
    (fun a b => (congrFun (helpers k _ a) b).le) hl (z := fun _ => .P) (by ptime)).uSpan hw.sys.points points
  obtain ⟨B, _, hB, secure⟩ := exists_system hΛ (hw.sys.real.app _ _ (by have := ht.fst; ptime)) cofactors
    (ι := fun a q => ι q a) (V := fun a q => V q a) hι hV hΓ
    (Z := fun a => 2 ^ Fintype.card (X a) * p a) (fun _ => pow (by omega)) seeds hpm hml
    (fun a => by have := wide a; omega) (fun a => (coins a).2.2.1) (fun a => (coins a).2.2.2.1)
    (fun a => (coins a).2.2.2.2) tables (fun a => (coins a).2.1) (fun a => (coins a).1) fun _ => le_rfl
  refine ⟨_, _, _, B, _, hB, fun a => ⟨by positivity, ?_⟩, fun γ _ e' ψ hψ good =>
    secure ψ hψ (fun k => shifts (k, true) ψ hψ good) (fun k => shifts (k, false) ψ hψ good)
      (random ψ hψ (shifts' ψ hψ good))⟩
  have := wide a
  rw [← pow_add, ← pow_add]
  exact pow (by omega)

end NoAdvice.Compression
