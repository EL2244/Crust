import NoAdvice.Compression.FromShifts
import NoAdvice.Compression.Proportions
import NoAdvice.Shifts.Invariance

/-! # A secure noise system from a set system

This is Proposition 19.8. The noise system is computed from the set system and from the shape of the circuits, without
their gates. Its security comes from `secure_shifts`, in every context in which the tools are secure and the gates are
hard. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice.Compression
open Finset Pke Pke.WeakPrfs Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Time Unif Noise
  Pke.IndependentFactors.Shift Sig Pass

section
variable {α : Type} {e : α → Unif.Tree} {nb c : ℕ} {u l D M N x : α → ℕ} {Nd J : α → Type} [∀ a, Fintype (Nd a)]
  [∀ a, Coded (Nd a)] [∀ a, Fintype (J a)] [∀ a, Coded (J a)] [∀ a, Nonempty (J a)]
  {σ : ∀ a, System (Nd a) (codes ht kk (u a / 2)) (Fin (N a))} {Γ : α → Circuits (R + 2)}
  {ids : ∀ a, Fin (nb * u a) → (codes ht kk (u a / 2)).Label}
  {Φ : ∀ a, Quad.Frame (Nd a) (J a) (Fin (x a)) (Fin (2 ^ (8 * u a))) (codes ht kk (u a / 2)) ht} (lam : α → ℕ)
  {Λ : ∀ a, Levels (σ a)} (top : ∀ a, (Λ a).B = ht + 1)

section Setting
variable [HasInput α] {i : Bool} (A B : ∀ a, Sys (world nK i (ids a) (σ a)))
  (T : ∀ a, ((sources i (A a).me).cutLaw (Φ a) (lam a) (Λ a) (top a)).Terms)

/-- Pads, rows and the quadratic generator are the tools that the reduction asks for. -/
theorem shiftLaws (hσ : USystem e σ) (hm : ∀ a, (Φ a).m = 24)
    (tree : SystemTools e σ J (fun a => Fin (x a)) (fun a => Fin (2 ^ (8 * u a))) lam fun a => 4 * (kk * u a))
    (cut : SecureLaw e fun a => (sources i (A a).me).cutLaw (Φ a) (lam a) (Λ a) (top a)) :
    ShiftLaws e (fun a => shiftSetting (D a) (Γ a) (Φ a) (lam a) (Λ a) (top a) (A a) (B a) (T a))
      (fun a => tools (Φ a) (lam a) (Λ a) (B a).me) fun a => 4 * (kk * u a) where
  law := cut
  stairs := ⟨(tree.pull (Extends.fst (ι := fun _ => ℕ)) :),
    fun p d _ => (Proportions.few_rows (Φ p.1) (lam p.1) (hm p.1) (Λ p.1) d :)⟩
  full := (tree .refl _ hσ.last fun _ => le_rfl).1
  upper := (tree .refl _ hσ.mid fun a => (σ a).mid_le_last).1
  falls := ⟨(tree.pull (Extends.fst (ι := fun _ => Srt)) :),
    fun p d _ => (Proportions.few_rows (Φ p.1) (lam p.1) (hm p.1) (Λ p.1) d :)⟩

/-- Hard gates are the circuits that the reduction asks for. -/
theorem hardParts (hΓ : UCircuits e Γ) (hard : HardGates e Γ fun a => 4 ^ N a) :
    HardParts e (T := fun a => shiftSetting (D a) (Γ a) (Φ a) (lam a) (Λ a) (top a) (A a) (B a) (T a))
      fun a => ⟨(Γ a).labels, (Γ a).e₀, (Γ a).out, (Γ a).pad, (Γ a).d, (Γ a).top, (Γ a).v₀⟩ := by
  rw [show (fun a => 4 ^ N a) = fun a => 2 ^ (2 * Fintype.card (Fin (N a))) by simp [pow_mul]] at hard
  exact {
    bits := .fin hΓ.r, κ := hΓ.κ, π := hΓ.π, e₀ := hΓ.e₀, d := hΓ.d, top := hΓ.top, labels := hard.labels,
    pad := hard.pad, function := hard.function, hint := hard.hint }

end Setting

/-- Every pair of systems of thin spaces over σ is invariant under shifts, wherever the tools are secure and the gates
are hard. -/
theorem hasShifts (sizes : ∀ a, Proportions c (l a) (D a) (M a) (x a) (J a) (σ a) (ids a) (Γ a))
    (chunks : PTime e fun a => 2 ^ u a) (halves : PTime e fun a => 2 ^ (u a / 2)) (hσ : USystem e σ) (hΛ : ULevels e Λ)
    (points : PBound e fun a => 2 ^ Fintype.card (Fin (N a))) (depth : PTime e fun a => depthAt (D a))
    (hΓ : UCircuits e Γ) (hΦ : UFrame e Φ) (hm : ∀ a, (Φ a).m = 24) (len : ∀ a, (Φ a).len = frameLen ht 24) (i : Bool) :
    HasShifts e (fun a => world nK i (ids a) (σ a)) (fun a => levelAt (D a)) (fun a => (2 ^ u a) ^ aa)
      (fun a => (2 ^ u a) ^ bb) (fun a => seedBound cc ht (levelAt (D a)) (nb * u a)) fun _ _ e' ψ =>
        SystemTools e' (fun a => σ (ψ a)) (fun a => J (ψ a)) (fun a => Fin (x (ψ a)))
          (fun a => Fin (2 ^ (8 * u (ψ a)))) (fun a => lam (ψ a)) (fun a => 4 * (kk * u (ψ a))) ∧
        (∀ Sr : ∀ a, Sources (codes ht kk (u a / 2)) ht (Ow ht), USources e Sr →
          SecureLaw e' fun a => (Sr (ψ a)).cutLaw (Φ (ψ a)) (lam (ψ a)) (Λ (ψ a)) (top (ψ a))) ∧
        HardGates e' (fun a => Γ (ψ a)) fun a => 4 ^ N (ψ a) := fun A hA sized b => by
  choose me levels legs helpers using sized
  have suits (c a) : Suits (D a) (A c a) := ⟨levels c a, legs c a, helpers c a⟩
  have other (a) : (A b a).me = !(A (!b) a).me := by rw [me, me, Bool.not_not]
  have hSr := uSources_sig (b := ht) (k := kk) halves (.const i) (hA !b).me
  -- The setting of the reduction is computed.
  obtain ⟨T, law⟩ := hSr.exists_terms hΦ hσ hΛ lam top
  let 𝕋 (a) := shiftSetting (D a) (Γ a) (Φ a) (lam a) (Λ a) (top a) (A (!b) a) (A b a) (T a)
  let _ (a) : (𝕋 a).IsCoded := by unfold 𝕋; infer_instance
  have graded (a) : (𝕋 a).Graded := (sizes a).graded _ _ _ _ _ (other a) (suits _ a)
  have small (a) : (𝕋 a).Small 1 (u a) aa bb cc :=
    (sizes a).small _ _ _ _ _ (hm a) (len a) (other a) (suits _ a) (suits _ a)
  have words : PTime (ext e fun _ => ℕ) fun q => 2 ^ (expDebt cc aa bb (min q.2 R) * u q.1) :=
    .constCases (I := Fin (R + 1)) (i := fun q => ⟨min q.2 R, Nat.lt_succ_of_le (min_le_right ..)⟩)
      (f := fun n (q : Σ _, ℕ) => 2 ^ (expDebt cc aa bb n * u q.1)) (fun _ => (chunks.two_pow_mul _).weaken)
      (PTime.var.minNat (.const R))
  have computed : USetting e 𝕋 := uSetting_setting hΦ hσ hΛ halves (.const i) (hA !b) (hA b) law
    ⟨cc, fun a => ⟨1, (small a).toBounded⟩⟩ words (.listing_fin hΓ.v.weaken .var) (.fin hΓ.w₀) (.fin hΓ.w₁)
    depth hΓ.v₀ (.lam (.fin hΓ.v) .var)
  -- So are the names of its parts.
  obtain ⟨nm, ledger, named⟩ := computed.exists_named small (.const (.inl none)) (fun _ => tyNum ht)
    (PTime.of_finite (e := e) (tyNum ht)) (fun _ => cell_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => le_rfl)
    (fun a => (legs _ a).ge) (fun a n hn => (congrArg (expDebt cc aa bb · * u a) (min_eq_left hn)).ge)
    fun a => (sizes a).names ((Nat.le_add_right ..).trans le_kk.1)
  obtain ⟨ι, _, _, V, listed, span, seeds, invariant⟩ := secure_shifts
    (T := fun a => ⟨⟨𝕋 a, nm a⟩, painted .., graded a, named a⟩)
    (Γ := fun a => ⟨(Γ a).labels, (Γ a).e₀, (Γ a).out, (Γ a).pad, (Γ a).d, (Γ a).top, (Γ a).v₀⟩) (m := fun _ => 24)
    ledger ⟨hΓ.labels, hΓ.pad, (hΓ.out.weaken.app _ _ PTime.var.fst).app _ _ PTime.var.snd, hΓ.v₀⟩
    (uTools_tools (lam := lam) hΦ hσ hΛ (hA b).me) (.const ee) points small
    (room := fun a => (sizes a).room _ _ _ _ _ (hm a))
    (depth := fun a =>
      ⟨(add_comm ..).trans_le (Nat.add_le_add (Nat.le_add_left ..) (sizes a).fits.depth), Nat.le_add_right ..⟩)
    (inp := fun a => ⟨Fin.val_injective, fun j => j.2.trans_le ((sizes a).helpers (suits b a) _), (sizes a).mid⟩)
    (good := fun a => good_tools _ _ _ (top a) _)
    (edges := fun a =>
      ((congrArg (· ^ _) card_chunk).trans_le (half_pow_le le_rfl)).trans (congrFun (helpers _ a) _).ge)
    (areas := fun a => ((Nat.le_add_left ..).trans le_kk.1).trans card_area.ge)
  refine ⟨ι, _, _, V, listed, span, fun a => by convert seeds a using 2 <;> rfl, ?_⟩
  rintro γ _ e' ψ hψ ⟨tree, cut, hard⟩
  have laws := shiftLaws (D := fun a => D (ψ a)) (Γ := fun a => Γ (ψ a)) (Φ := fun a => Φ (ψ a)) (fun a => lam (ψ a))
    (fun a => top (ψ a)) (fun a => A (!b) (ψ a)) (fun a => A b (ψ a)) (fun a => T (ψ a)) (hσ.pull ψ hψ)
    (fun a => hm (ψ a)) tree (cut _ hSr :)
  have parts := hardParts (D := fun a => D (ψ a)) (Φ := fun a => Φ (ψ a)) (fun a => lam (ψ a)) (fun a => top (ψ a))
    (fun a => A (!b) (ψ a)) (fun a => A b (ψ a)) (fun a => T (ψ a)) (hΓ.pull ψ hψ) hard
  exact invariant ψ hψ laws parts

end

/-- **Proposition 19.8.** A computed set system and circuits of the right proportions (see `Proportions`) give a
computed noise system, which compresses by the factor 2^l. It is secure against algorithms wherever the pads, the rows
and the quadratic generator are secure and the gates of the circuits are hard. -/
theorem exists_system_of_tools : ∃ (k : ℕ) (_ : NeZero k), ka * 5 < k ∧ Fintype.card (Sig.Cell ht) < k ∧ ∀ b, ∃ c,
    (∀ u, c ≤ u → (codes ht k (u / 2)).Small k 1 u) ∧
    ∀ {α : Type} {e : α → Unif.Tree} {u l p D M N x lam : α → ℕ} {Nd J : α → Type} [∀ a, Fintype (Nd a)]
      [∀ a, Coded (Nd a)] [∀ a, Fintype (J a)] [∀ a, Coded (J a)] [∀ a, Nonempty (J a)]
      {σ : ∀ a, System (Nd a) (codes ht k (u a / 2)) (Fin (N a))} {Λ : ∀ a, Levels (σ a)} (top : ∀ a, (Λ a).B = ht + 1)
      {ids : ∀ a, Fin (b * u a) → (codes ht k (u a / 2)).Label} {Γ : α → Circuits (R + 2)},
      PTime e (fun a => 2 ^ u a) → USystem e σ → ULevels e Λ → Unif.Listed e J → PBound e (fun a => 2 ^ N a) →
      PTime e D → PTime e x → PTime e ids → UCircuits e Γ →
      (∀ a, p a = c * u a * (D a + 1) ∧ c * (D a + 1) ≤ u a ∧ (M a + D a + 2) ^ (c * (D a + 1)) ≤ 2 ^ u a ∧
        k * u a ≤ l a ∧ Fintype.card (Nd a) ≤ 2 ^ u a ∧ Fintype.card (J a) ≤ 2 ^ u a ∧ x a ≤ 2 ^ u a ∧ 0 < (σ a).mid ∧
        (σ a).Meets ka (10 * l a) ∧ Module.finrank F2 ((σ a).space ka) * 2 ^ (9 * l a) ≤ 2 ^ N a ∧
        (∀ t : Finset (Lit (Nd a) (codes ht k (u a / 2))), NoClash t → #t ≤ nR → ∃ i, ∀ l ∈ t, l.Holds (ids a i)) ∧
        (Γ a).Fits (M a) (D a)) →
      ∃ (d s Z : α → ℕ) (B : ∀ a, BlockSystem (Fin (N a)) (p a) (d a) (s a) (Z a)) (_ : ∀ a, BlockCodes (B a)),
        UBlockSystem e B ∧ (∀ a, 0 < s a ∧ s a * d a * 2 ^ l a ≤ 2 ^ N a) ∧
        ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
          SystemTools e' (fun a => σ (ψ a)) (fun a => J (ψ a)) (fun a => Fin (x (ψ a)))
            (fun a => Fin (2 ^ (8 * u (ψ a)))) (fun a => lam (ψ a)) (fun a => 4 * (k * u (ψ a))) →
          (∀ (Φ : ∀ a, Quad.Frame (Nd a) (J a) (Fin (x a)) (Fin (2 ^ (8 * u a))) (codes ht k (u a / 2)) ht)
            (Sr : ∀ a, Sources (codes ht k (u a / 2)) ht (Ow ht)), UFrame e Φ → USources e Sr → (∀ a, (Φ a).len ≤ k) →
            SecureLaw e' fun a => (Sr (ψ a)).cutLaw (Φ (ψ a)) (lam (ψ a)) (Λ (ψ a)) (top (ψ a))) →
          HardGates e' (fun a => Γ (ψ a)) (fun a => 4 ^ N (ψ a)) → SecureSystem e' fun a => B (ψ a) := by
  refine ⟨kk, inferInstance, le_kk.2.2.1, (Nat.le_add_left ..).trans_lt le_kk.2.2.2.1, fun nb => ?_⟩
  obtain ⟨c, large⟩ := exists_large nb
  refine ⟨c, fun _ => codes_small large,
    fun {α e u l p D M N x lam Nd J _ _ _ _ _ σ Λ} top {ids Γ} chunks hσ hΛ hJ points hD hx hids hΓ sizes => ?_⟩
  choose hp hu circuits wide nodes indices secrets mid meets thin rich fits using sizes
  obtain rfl := funext hp
  have sizes (a) : Proportions c (l a) (D a) (M a) (x a) (J a) (σ a) (ids a) (Γ a) :=
    ⟨large, hu a, circuits a, wide a, nodes a, indices a, secrets a, mid a, meets a, thin a, rich a, fits a⟩
  have le_u (a) := (sizes a).fit.le_u
  have hN (a) := Fintype.card_fin (N a)
  have points' : PBound e fun a => 2 ^ Fintype.card (Fin (N a)) := points.of_le fun a => two_pow_le (hN a).le
  have depth : PTime e fun a => depthAt (D a) := (PTime.const _).addNat hD
  have bits : PTime e u := chunks.log2.congr fun _ => Nat.log2_two_pow.symm
  have half : PTime e fun a => u a / 2 := bits.divNat (.const 2)
  have halves : PTime e fun a => 2 ^ (u a / 2) :=
    .powNat (.const 2) half (chunks.pbound.of_le fun _ => two_pow_le (Nat.div_le_self ..))
  -- The frame Φ gives every index a name of at most 24 chunks.
  obtain ⟨Φ, hΦ, frame⟩ := exists_uframe_sig (b := ht) (k := kk) (m := 24) (by omega) half halves hσ.nodes hJ (.fin hx)
    (.fin (chunks.two_pow_mul 8)) (fun a => (nodes a).trans (two_pow_le (by have := le_u a; omega)))
    (fun a => (indices a).trans (two_pow_le (by have := le_u a; omega)))
    (fun a => (Fintype.card_fin _).trans_le ((secrets a).trans (two_pow_le (by have := le_u a; omega))))
    (fun a => (Fintype.card_fin _).trans_le (two_pow_le (by have := le_u a; omega))) le_kk.2.1
    fun a => (sizes a).fit.areas
  have len (a) := (frame a).2.2.2
  -- The noises and the coins use two sets of codes, and invariance under shifts holds for both.
  have shifts := hasShifts lam top sizes chunks halves hσ hΛ points' depth hΓ hΦ (fun a => (frame a).2.1) len
  have world (i) := uWorld_sig (nK := nK) halves hσ (.const i) hids
  refine (exists_system_of_shifts (uExtras_sig halves hσ hids) (world false) (world true)
    (fun a => extras_co nK (ids a) (σ a) (ids a)) (fun a => extras_row nK (ids a) (σ a) (ids a)) (fun _ => rfl) points'
    (depth.succ.addNat (.const _)) (chunks.powConst aa) (chunks.powConst bb) (listed_names_sig halves) (shifts false)
    (shifts true) (fun a => (sizes a).world_small false) (m := u) (fun a => ?spans)
    (fun a => (sizes a).names le_kk.2.2.2.2.1) meets (fun a => (thin a).trans_eq (congrArg _ (hN a).symm))
    (fun a => large.seeds _ _ (by have := le_u a; omega)) (fun a => (sizes a).fit.tables)
    fun a => by have := le_u a; have := (sizes a).fit.le_l; omega).imp ?_
  case spans =>
    exact (pow_mul' ..).ge.trans (two_pow_le ((Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_left _ (by decide)).trans le_kk.2.2.2.2.1)).trans (wide a)))
  rintro d ⟨s, Z, B, _, computed, good, secure⟩
  exact ⟨s, Z, B, _, computed, fun a => ⟨(good a).1, (good a).2.trans (two_pow_le (hN a).le)⟩,
    fun γ _ e' ψ hψ tree cut hard =>
      secure ψ hψ ⟨tree, fun Sr hSr => cut Φ Sr hΦ hSr fun a => (len a).trans_le le_kk.2.1, hard⟩⟩

end NoAdvice.Compression
