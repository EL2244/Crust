import BlockCiphers.SumsOfProducts.NormalForm.GatesAmongPlayers
import BlockCiphers.SumsOfProducts.NormalForm.IteratedRowLemma

/-! The gates of a single layer are numbered by `H` coordinates. If their inputs are additive over a family of
windows, then after few questions their outputs are additive over a new family (`exists_layer`). The teams that this
step needs are found by exhaustive search (`exists_teams`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

open Finset Module

/-- A search finds the teams. -/
theorem exists_teams {α : Type u} {e : α → Unif.Tree} {g b : ℕ} {l l' K u : α → ℕ} (hb : 0 < b)
    (hl : PTime e l) (hl' : PTime e l') (hK : PTime e K) (hu : Budget e u)
    (h : ∀ a, (∃ g' ≤ g, 0 < g' ∧ g' * l' a ≤ l a ∧ l a ≤ 2 * g' * l' a ∧ K a ^ g' ≤ 2 ^ l' a) ∧ l a ≤ u a ∧
      K a ≤ u a) :
    ∃ I : ∀ a, Fin (K a) → (Fin (l' a) ↪ Fin (l a)), (PTime e fun a k p => I a k p) ∧
      ∀ a (Z : Finset (Fin (l a))), 36 * b ^ 2 * #Z ≤ 2 * l a → #{k | l' a / b < #{p | I a k p ∈ Z}} ≤ g := by
  have hbud {n : α → ℕ} (hn : ∀ a, n a ≤ (u a + 1) ^ 3) : PBound e fun a => 2 ^ n a := hu.pbound 1 fun a =>
    Nat.pow_le_pow_right two_pos ((hn a).trans (by rw [one_mul]; gcongr <;> omega))
  have hsets : Listed e fun a => Finset (Fin (l a)) := .finset (.fin hl) (hbud fun a => by
    simpa using ((h a).2.1.trans (Nat.le_succ _)).trans (Nat.le_self_pow three_ne_zero _))
  have hmaps : PBound e fun a => (l a ^ l' a) ^ K a := by
    refine (hbud (n := fun a => l a * l' a * K a) fun a => ?_).of_le fun a => ?_
    · obtain ⟨⟨g', -, hg, h₁, -⟩, h₂, h₃⟩ := h a
      have := (Nat.le_mul_of_pos_left _ hg).trans h₁
      rw [pow_three']
      gcongr <;> omega
    · rw [pow_mul]
      exact Nat.pow_le_pow_left (pow_le_two_pow_mul _ _) _
  have hall : Listed e fun a => Fin (K a) × Fin (l' a) → Fin (l a) :=
    .pi (by ptime) (by ptime) (hmaps.of_le fun a => by simp [← pow_mul, mul_comm])
  obtain ⟨I, hI, good⟩ := PDec.exists_ptime (p := fun a I => (∀ k p p', I (k, p) = I (k, p') → p = p') ∧
      ∀ Z : Finset (Fin (l a)), 36 * b ^ 2 * #Z ≤ 2 * l a → #{k | l' a / b < #{p | I (k, p) ∈ Z}} ≤ g) hall (by ptime)
    fun a => let ⟨_, le, hg, h₁, h₂, h₃⟩ := (h a).1
      let ⟨I, hI⟩ := exists_teams_div hg hb h₁ h₂ h₃
      ⟨fun x => I x.1 x.2, fun k _ _ h => (I k).injective h, fun Z hZ => (hI Z hZ).trans le⟩
  refine ⟨fun a k => ⟨fun p => I a (k, p), (good a).1 k⟩, ?_, fun a => (good a).2⟩
  change PTime e fun a k p => I a (k, p)
  ptime

/-- If bits are known up to the sums of the `p k i`, then a computed function of these bits is a computed
function of the `p k i`. -/
theorem UKnows.of_pieces {α : Type u} {e : α → Unif.Tree} {Ω Ans Tb : α → Type} [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
    [∀ a, Coded (Tb a)] [∀ a, Finite (Tb a)] {H : ℕ} {ans : ∀ a, Ans a → Ω a → F2} {σ : ∀ a, Tb a → Ω a → F2}
    {p : ∀ a, Tb a → Fin H → Ω a → F2} (hTb : Listed e Tb)
    (h : UDet (ext e Tb) (fun x => ans x.1) fun x => σ x.1 x.2 + ∑ i, p x.1 x.2 i) :
    UKnows e (fun a => Sum.elim (ans a) fun y : Fin H × Tb a => p a y.2 y.1) σ :=
  have hp := (UKnows.inr (w := ans) (w' := fun a (y : Fin H × Tb a) => p a y.2 y.1) ((Listed.const _).prod hTb)).2.pull
    (fun x : Σ _ : Σ a, Tb a, Fin H => ⟨x.1.1, x.2, x.1.2⟩)
    (PTree.self.fst.fst.node (PTree.self.snd.node PTree.self.fst.snd))
  ⟨hTb, (h.inl.add (.sum (T := fun _ => univ) (f := fun x i => p x.1 x.2 i) (.const _) hp)).congr
    fun _ => (add_add_cancel_right ..).symm⟩

/-- A single layer: gates on tables of bits additive over `𝓕` become additive over `𝓕'`. -/
theorem exists_layer {a₀ b ρ : ℕ} (ha : 0 < a₀) (hb : 0 < b) (hρ : 1 ≤ ρ) (H : ℕ) :
    ∀ Λ : ℕ, ∃ Λt : ℕ, ∀ c : ℕ, ∃ Λ' w₀ : ℕ, ∀ g > 0, ∀ w ≥ w₀, ∀ μ j D A : ℕ, ∃ D' A' u₀ : ℕ, ∀ Dm : ℕ, 1 ≤ Dm →
    ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (X : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)] (l u S M : α → ℕ)
      (𝓕 : FamilyOn X l (w ^ a₀)), 𝓕.Computed e → PTime e u → Budget e u →
    (∀ a, u₀ ≤ u a ∧ (𝓕.get a).Bounded (S a) ((w ^ a₀) ^ Λ) Dm (M a) ∧ (w ^ a₀) ^ (l a * Λt) ≤ u a ∧
      u a ≤ (w ^ a₀) ^ (l a * c) ∧ 2 ^ l a ≤ u a ∧ S a ^ (2 * μ) ≤ u a ∧ 36 * b ^ 2 * 𝓕.z a ≤ l a) →
    ∃ (l' S' : α → ℕ) (𝓕' : FamilyOn X l' (w ^ a₀)) (Wn : α → Type) (_ : ∀ a, Coded (Wn a))
      (_ : ∀ a, Fintype (Wn a)) (Win : ∀ a, Wn a → Submodule F2 (X a → F2)),
      𝓕'.Computed e ∧
      UWindowsOf (W := w ^ a₀) e (2 * H + 1) (fun a l₁ 𝓖 => l₁ = l a ∧
        𝓖.Bounded (S a) ((w ^ a₀) ^ Λ') (Dm * w ^ H) (M a) ∧ b * 𝓖.z ≤ l₁) Win ∧
      (∀ a, g * l' a ≤ l a ∧ l a ≤ 2 * g * l' a ∧ S' a ^ μ ≤ u a ∧
        (𝓕'.get a).Bounded (S' a) ((w ^ a₀) ^ Λ') (Dm * w ^ H) (M a) ∧ b * 𝓕'.z a ≤ l' a ∧
        Fintype.card (Wn a) ≤ (2 * H + 1) * u a ^ ρ) ∧
      ∀ ⦃α' : Type u⦄ (e' : α' → Unif.Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
      ∀ (At Ans Tb : α' → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
        [∀ a, Coded (Tb a)] [∀ a, Fintype (Tb a)]
        (L : ∀ a, Submodule F2 (X (φ a) → F2) → Submodule F2 ((At a → F2) → F2))
        (m : α' → ℕ) (ans : ∀ a, Ans a → (At a → F2) → F2)
        (σ : ∀ a, Tb a → (Fin H → Fin (u (φ a) ^ ρ)) → (At a → F2) → F2),
      UForms e' L → Listed e' Ans → Listed e' Tb → PTime e' m → (Budget e' fun a => m a * u (φ a) ^ (5 * H + 2)) →
      (∀ a, 1 ≤ m a ∧ m a ≤ u (φ a) ^ A ∧ Fintype.card (Tb a) ≤ m a ∧ Fintype.card (At a) ≤ 2 ^ m a) →
      UAdditive D (j + 1) (ext e' fun a => Tb a × (Fin H → Fin (u (φ a) ^ ρ))) (fun p => m p.1) (fun p => u (φ p.1) ^ A)
        (fun p c => L p.1 (𝓕.window (φ p.1) c)) (fun p => ans p.1) (fun p => σ p.1 p.2.1 p.2.2) →
      ∀ f : ∀ a, (Fin H → Fin (u (φ a) ^ ρ)) → (At a → F2) → F2,
      UDet (ext e' fun a => Fin H → Fin (u (φ a) ^ ρ)) (fun x => Sum.elim (ans x.1) fun k => σ x.1 k x.2)
        (fun x => f x.1 x.2) →
      ∃ (New : α' → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
        UAsks D' (j + 1) e' (fun a => m a * u (φ a) ^ (5 * H + 2)) (fun a => u (φ a) ^ A')
          (fun a => 2 * (m a * u (φ a) ^ (ρ + (5 * H + 1)))) (fun a x => L a (Win (φ a) x)) ans q ∧
        UAdditive D' (j + 2) (ext e' fun a => Fin H → Fin (u (φ a) ^ ρ)) (fun x => m x.1 * u (φ x.1) ^ (5 * H + 2))
          (fun x => u (φ x.1) ^ A') (fun x c => L x.1 (𝓕'.window (φ x.1) c))
          (fun x => Sum.elim (ans x.1) (q x.1)) fun x => f x.1 x.2 := by
  intro Λ
  have hb₁ : 36 ≤ 36 * b ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨Λt, h₁⟩ := exists_coordinates.{u} ha (b := 36 * b ^ 2) (by omega) ρ H Λ
  refine ⟨Λt, fun c => ?_⟩
  obtain ⟨Λ', w₀, h₁⟩ := h₁ c
  refine ⟨Λ' * H + (Λ' + Λt), max w₀ 1, fun g hg w hw μ j D A => ?_⟩
  have hw₁ : 1 ≤ w := le_of_max_le_right hw
  obtain ⟨D₁, A₁, u₁, h₁⟩ := h₁ j D A
  obtain ⟨k, hk⟩ := exists_players g (w * (a₀ * (2 * g * c))) μ H
  obtain ⟨D₂, A₂, t₀, h₂⟩ := exists_gates_teams.{u} (j + 1) H (k * (ρ + A₁ + (A + 5 * H))) g D₁ (w ^ a₀)
  obtain ⟨u₂, hk⟩ := hk t₀
  refine ⟨max D₁ D₂, A₁ + (H + A₂), max (max u₁ u₂) ((w ^ a₀) ^ (g * c) + 1),
    fun Dm hDm α e X _ _ l u S M 𝓕 h𝓕 hu hbud hyp => ?_⟩
  simp only [forall_and] at hyp
  obtain ⟨hu₀, hB, hlo, hhi, hlu, hS, hz⟩ := hyp
  have hu₁ (a) : 1 ≤ u a := by have := hu₀ a; omega
  have hl := h𝓕.places
  have hRow : Listed e fun a => Fin (u a ^ ρ) := by ptime
  obtain ⟨𝓛, lab, Wn, _, _, Win, h𝓛, hWin, hsize, h₁⟩ := h₁ w (le_of_max_le_left hw) Dm hDm e X
    (fun a => Fin (u a ^ ρ)) l u S M 𝓕 h𝓕 hRow hu hbud
    fun a => ⟨by have := hu₀ a; omega, hB a, hlo a, hhi a, hlu a, by simp⟩
  -- players and teams
  have hdiv (a) := le_two_pow_div hw₁ hg (by have := hu₀ a; omega) (hhi a)
  obtain ⟨t, ht, hnum⟩ := PDec.exists_ptime_nat (p := fun a t => t₀ ≤ t ∧ 1 ≤ t ∧ u a ≤ t ^ k ∧ H * t ≤ u a ∧
      (H * t) ^ (2 * μ) ≤ u a ∧ t ^ g ≤ 2 ^ (l a / g)) hu.pbound (by ptime [PDec.le_pow]) fun a =>
    let ⟨t, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hk (u a) (by have := hu₀ a; omega)
    ⟨t, h₃, h₀, h₁, h₂, h₄, h₅, h₆ _ (hdiv a).2⟩
  simp only [forall_and] at hnum
  obtain ⟨htu, ht₀, ht₁, hut, hHt, hHμ, htg⟩ := hnum
  have hl' : PTime e fun a => l a / g := by ptime
  have hz' : PTime e fun a => l a / g / b := by ptime
  obtain ⟨I, hI, good⟩ := exists_teams hb hl hl' ht hbud fun a =>
    ⟨⟨g, le_rfl, hg, Nat.mul_div_le _ g, (hdiv a).1, htg a⟩, Nat.lt_two_pow_self.le.trans (hlu a), htu a⟩
  have hteam (i) := (h𝓛 i).1.team hl' (fun _ => Nat.div_le_self ..) hI hz'
  have hz𝓛 (a i) : 36 * b ^ 2 * (𝓛 i).z a ≤ 2 * l a := ((hsize a).1 i).2.trans (by have := hz a; omega)
  have hscale (a) (i : ℕ) (hi : i ≤ ρ + A₁ + (A + 5 * H)) : u a ^ i ≤ t a ^ (k * (ρ + A₁ + (A + 5 * H))) := by
    rw [pow_mul]
    gcongr
    exacts [(hu₁ a).trans (hut a), hut a]
  have h₂ := h₂ e X (fun a => Fin (u a ^ ρ)) l _ _ t 𝓛 lab I h𝓛 hteam hI hRow hl' fun a =>
    ⟨ht₀ a, by simpa using hscale a ρ (by omega), fun i Z hZ => good a Z (le_trans (by gcongr) (hz𝓛 a i))⟩
  have hW : 1 ≤ w ^ a₀ := Nat.one_le_pow _ _ hw₁
  have hbz {z l : ℕ} (h : 36 * b ^ 2 * z ≤ 2 * l) : b * z ≤ l := by nlinarith [Nat.zero_le (b * z)]
  refine ⟨fun a => l a / g, fun a => H * (S a * t a),
    .join (fun i => (𝓛 i).team I fun a => l a / g / b) fun a => l a / g / b, fun a => Wn a ⊕ Fin H × Fin (u a ^ ρ),
    inferInstance, inferInstance, fun a => Sum.elim (Win a) fun x => (𝓛 x.1).window a (lab x.1 a x.2),
    .join h𝓕.letters hl' (h𝓕.two_pow.two_pow_of_le fun _ => Nat.div_le_self ..) hteam hz',
    ((hWin.mono le_rfl fun a _ _ h => ⟨h.1, h.2.1.mono le_rfl (by gcongr; omega) le_rfl,
        hbz (by have := hz a; have := h.1; rw [h.2.2]; omega)⟩).sum (.lists hRow h𝓛 fun i a =>
      ⟨rfl, ((hsize a).1 i).1.mono le_rfl (by gcongr; omega) le_rfl, hbz (hz𝓛 a i)⟩)).mono (by omega) fun _ _ _ => id,
    fun a => ⟨Nat.mul_div_le _ g, (hdiv a).1, ?_, ?_, Nat.mul_div_le _ b, ?_⟩, ?_⟩
  · beta_reduce
    rw [mul_left_comm, mul_pow]
    exact mul_le_of_sq_le ((pow_mul' _ _ _).ge.trans (hS a)) ((pow_mul' _ _ _).ge.trans (hHμ a))
  · exact (Family.Bounded.join fun i => ((hsize a).1 i).1.team (I a)).mono le_rfl
      ((pow_mul ..).ge.trans (by gcongr; omega)) le_rfl
  · rw [Fintype.card_sum]
    exact (Nat.add_le_add (hsize a).2 (by simp)).trans (windows_le hρ)
  -- the circuits involved
  intro α' e' φ hφ At Ans Tb _ _ _ _ _ _ L m ans σ hL hAns hTb hm hbud' hyp hσ f hf
  simp only [forall_and] at hyp
  obtain ⟨hm₀, hmA, cTb, cAt⟩ := hyp
  have hm₁ (a) : m a ≤ m a * u (φ a) ^ (5 * H) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (hu₁ _))
  have hm₂ (a) (x : ℕ) (hx : x ≤ u (φ a)) : m a * u (φ a) ^ (5 * H) * x ≤ m a * u (φ a) ^ (5 * H + 2) := by
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (hx.trans (Nat.le_self_pow two_ne_zero _))
  have htpow (a) (i : ℕ) (hi : i ≤ H + A₂) : t a ^ i ≤ u a ^ (A₁ + (H + A₂)) := by
    gcongr
    exacts [hu₁ a, htu a, by omega]
  obtain ⟨New₁, _, _, q₁, hask₁, p, hp, hσp⟩ := h₁ e' φ hφ At Ans Tb L m ans σ hL hAns hTb hm
    (hbud'.mono fun a => by simpa only [pow_succ _ (5 * H), mul_assoc] using hm₂ a _ le_rfl)
    (fun a => ⟨hm₀ a, hmA a, cTb a, cAt a⟩) hσ
  have hpieces := UKnows.of_pieces (e := ext e' fun a => Fin H → Fin (u (φ a) ^ ρ))
    (ans := fun x => Sum.elim (ans x.1) (q₁ x.1)) (σ := fun x k => σ x.1 k x.2) (p := fun x k => p x.1 k x.2)
    (hTb.pull _ ptree_ext) (hσp.pull (fun x : Σ x : Σ a, Fin H → Fin (u (φ a) ^ ρ), Tb x.1 => ⟨x.1.1, x.2, x.1.2⟩)
      (PTree.self.fst.fst.node (PTree.self.snd.node PTree.self.fst.snd)))
  obtain ⟨New₂, _, _, q₂, hask₂, hadd⟩ := h₂ e' φ hφ At (fun a => Ans a ⊕ New₁ a) Tb L
    (fun a => m a * u (φ a) ^ (5 * H)) (fun a => m a * u (φ a) ^ (5 * H + 2)) (fun a => Sum.elim (ans a) (q₁ a))
    hL (hAns.sum hask₁.listed) hTb (hm.mulNat ((hu.pull φ hφ).powConst _)) (hbud'.mono fun a => hm₂ a _ (htu _))
    (fun a => ⟨(hm₀ a).trans (hm₁ a), le_trans (by rw [pow_add]; gcongr; exact hmA a) (hscale _ (A + 5 * H) (by omega)),
      (cTb a).trans (hm₁ a), (cAt a).trans (Nat.pow_le_pow_right two_pos (hm₁ a)), hm₂ a _ (htu _),
      by rw [mul_left_comm]; exact hm₂ a _ (hHt _)⟩) p
    (fun i => (hp i).mono le_rfl (fun _ => le_rfl) (fun _ => hscale _ A₁ (by omega)) fun _ => le_rfl) f
    (hf.of_knows ((UKnows.inl (hAns.pull _ ptree_ext)).weaken.sumElim hpieces))
  refine ⟨fun a => New₁ a ⊕ New₂ a, inferInstance, inferInstance, fun a => Sum.elim (q₁ a) (q₂ a), ?_,
    (hadd.mono (le_max_right _ _) (fun _ => le_rfl) fun _ => htpow _ _ le_rfl).of_knows
      ((UKnows.assoc hAns hask₁.listed hask₂.listed).pull _ ptree_ext)⟩
  refine (((hask₁.mono (le_max_left _ _) (fun a => by simpa using hm₂ a 1 (hu₁ _))
    (fun a => Nat.pow_le_pow_right (hu₁ _) (Nat.le_add_right ..)) fun _ => le_rfl).mono_windows (ρ := fun _ => .inl)
    PTime.var.inl fun _ _ => le_rfl).trans hAns
    ((hask₂.mono (le_max_right _ _) (fun _ => le_rfl) (fun _ => htpow _ _ (Nat.le_add_left ..))
    fun _ => le_rfl).mono_windows (ρ := fun _ => .inr) PTime.var.inr fun _ _ => le_rfl)).mono_count fun a => ?_
  simpa using questions_le (hu₁ _) (hHt _)

end Pke.UNormalForm
