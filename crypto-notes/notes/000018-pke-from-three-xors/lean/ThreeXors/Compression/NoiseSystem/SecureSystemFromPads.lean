import ThreeXors.Compression.NoiseSystem.ConstantsOfNoiseSystem
import ThreeXors.Compression.NoiseSystem.SecureSystemFromInvariance
import ThreeXors.Compression.NoiseSystem.WeakerSecurityBounds
import ThreeXors.IndependentFactors.Rows.PadsAndRows
import ThreeXors.IndependentFactors.RunningTime.NamesForFirstComponent
import ThreeXors.IndependentFactors.RunningTime.SettingForExplicitCodes
import ThreeXors.IndependentFactors.Shifts.Reduction.InvarianceFromHintProblem

/-! # The noise system of public data

Theorem 28.1, with Theorem 27.20 and the running times of Proposition 29.9(b). From public data a noise system is
computed in polynomial time. It is secure if the data are hard: the tree has pads and secure row schemes, the generator
family is secure, and the circuit pair is hard. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif Noise Quad Sig

variable {α : Type} {e : α → Unif.Tree} {b k : ℕ} [NeZero k] {h lam : α → ℕ} {Nd X J V Jx : α → Type} {c : α → Bool}
  [∀ a, Coded (Nd a)] [∀ a, Coded (X a)] [∀ a, Coded (J a)] [∀ a, Coded (V a)] [∀ a, Coded (Jx a)]
  [∀ a, Fintype (Nd a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (J a)] [∀ a, Fintype (V a)]
  [∀ a, Fintype (Jx a)] {σ : ∀ a, System (Nd a) (codes b k (h a)) (X a)}
  {Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (codes b k (h a)) b} {Λ : ∀ a, Levels (σ a)}

/-- The factor tools are computable in polynomial time. -/
theorem uTools_tools (hΦ : UFrame e Φ) (hσ : USystem e σ) (hΛ : ULevels e Λ) (hc : PTime e c) :
    UTools e fun a => tools (Φ a) (lam a) (Λ a) (c a) :=
  have lane (t : Srt) : PTime e fun a => (.lane (c a) t : Holder b) := (hc.pair (.const _)).inl.inr
  ⟨⟨b, fun _ => rfl⟩, .pi_const fun t => .pi_const fun _ => ptime_codeAt (lane t) (.const _),
    .pi_const fun t => ptime_codeAt (lane t) (.const _),
    uFall_fallAt (hΦ.pull _ ptree_ext) (hσ.pull _ ptree_ext) (hΛ.pull _ ptree_ext)
      (hc.weaken.pair PTime.var.inr).inl.inr⟩

end Pke.IndependentFactors.Time

namespace Pke.WeakPrfs

open Finset Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Time Unif Noise
  Pke.IndependentFactors.Shift Sig Pass

/-- A form of **Theorem 28.1**. There are a number `k` of regions and, for `b * u` reference labels, a constant `c` with
the following property. If public data (Definition 27.19) are computable in polynomial time, then so is a noise system
with p = cu(D + 1) and compression exponent `l`. For S ≥ 2^(cN), it is (S, 1/S)-secure if the data are
(S³, 1/S³)-hard. -/
theorem exists_uBlockSystem' : ∃ (k : ℕ) (_ : NeZero k), ka * 5 < k ∧ Fintype.card (Sig.Cell ht) < k ∧ ∀ b, ∃ c,
    (∀ u, c ≤ u → (codes ht k (u / 2)).Small k 1 u) ∧
    -- The data: a set system `σ` on `N` coordinates, its filtration `Λ`, reference labels `ids` and a circuit pair `Γ`.
    ∀ {α : Type} {e : α → Unif.Tree} {u l p D M N x lam : α → ℕ} {Nd J : α → Type}
      [∀ a, Fintype (Nd a)] [∀ a, Coded (Nd a)] [∀ a, Fintype (J a)] [∀ a, Coded (J a)] [∀ a, Nonempty (J a)]
      {σ : ∀ a, System (Nd a) (codes ht k (u a / 2)) (Fin (N a))} {Λ : ∀ a, Levels (σ a)} (top : ∀ a, (Λ a).B = ht + 1)
      {ids : ∀ a, Fin (b * u a) → (codes ht k (u a / 2)).Label} {Γ : α → Circuits (R + 2)},
      -- They are computed from the input `e a` in polynomial time, and tables have polynomial length.
      PTime e (fun a => 2 ^ u a) → USystem e σ → ULevels e Λ → Unif.Listed e J → PBound e (fun a => 2 ^ N a) →
      PTime e D → PTime e x → PTime e ids → UCircuits e Γ →
      -- They satisfy the conditions of Definition 27.19.
      (∀ a, p a = c * u a * (D a + 1) ∧ c * (D a + 1) ≤ u a ∧ (M a + D a + 2) ^ (c * (D a + 1)) ≤ 2 ^ u a ∧
        k * u a ≤ l a ∧ Fintype.card (Nd a) ≤ 2 ^ u a ∧ Fintype.card (J a) ≤ 2 ^ u a ∧ x a ≤ 2 ^ u a ∧ 0 < (σ a).mid ∧
        (σ a).Meets ka (10 * l a) ∧ Module.finrank F2 ((σ a).space ka) * 2 ^ (9 * l a) ≤ 2 ^ N a ∧
        (∀ t : Finset (Lit (Nd a) (codes ht k (u a / 2))), NoClash t → #t ≤ nR → ∃ i, ∀ l ∈ t, l.Holds (ids a i)) ∧
        (Γ a).Fits (M a) (D a)) →
      -- Then there is a computable noise system.
      ∃ (d s Z : α → ℕ) (B : ∀ a, BlockSystem (Fin (N a)) (p a) (d a) (s a) (Z a)) (_ : ∀ a, BlockCodes (B a)),
        UBlockSystem e B ∧ ∀ a, 0 < s a ∧ s a * d a * 2 ^ l a ≤ 2 ^ N a ∧ ∀ S, 2 ^ (c * N a) ≤ S →
          -- It is secure if the pads and row schemes, the generator family and the circuit pair are.
          PadsAndRows (σ a) (J a) (Fin (x a)) (Fin (2 ^ (8 * u a))) (lam a) (4 * (k * u a)) (S ^ 3) (1 / S ^ 3) →
          (∀ (Φ : Quad.Frame (Nd a) (J a) (Fin (x a)) (Fin (2 ^ (8 * u a))) (codes ht k (u a / 2)) ht)
            (Sr : Sources (codes ht k (u a / 2)) ht (Ow ht)), Φ.len ≤ k →
            (Sr.cutLaw Φ (lam a) (Λ a) (top a)).Holds (S ^ 3) (1 / S ^ 3)) →
          HardCircuit (Γ a) (4 ^ N a) (S ^ 3) (1 / S ^ 3) → (B a).Secure S (1 / S) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Choose the constants. The signature is small for u ≥ c.
  have cells : c₀ ht < kk := le_kk.2.2.2.1
  refine ⟨kk, inferInstance, le_kk.2.2.1, (Nat.le_add_left ..).trans_lt cells, fun nb => ?_⟩
  obtain ⟨c, hc⟩ := exists_large nb
  have codes (u) (hu : c ≤ u) : (codes ht kk (u / 2)).Small kk 1 u :=
    have : kk ≤ u / 2 := (Nat.le_div_iff_mul_le two_pos).2 ((mul_comm ..).trans_le
      ((le_add_right (le_add_right (le_add_right (Nat.le_add_right ..)))).trans (hc.chunks.trans hu)))
    small_codes le_rfl cells (by omega) ((Nat.mul_le_mul_right _ (cells.le.trans (this.trans
      Nat.lt_two_pow_self.le))).trans ((pow_add ..).ge.trans (pow (by omega))))
  refine ⟨c, codes, fun {α e u l p D M N x lam Nd J _ _ _ _ _ σ Λ} top {ids Γ} chunks hσ hΛ hJ points hD hx hids hΓ
    sizes => ?_⟩
  -- Arithmetic: 2^u is at most the cube of the number of chunks, so there are enough names.
  choose hp hu circuits wide nodes cJ cx mid meets dim rich fits using sizes
  obtain rfl := funext hp
  have f (a) := hc.fit (hu a) (circuits a) (wide a)
  have hC (a) := codes (u a) ((Nat.le_mul_of_pos_right c (Nat.succ_pos _)).trans (hu a))
  have le_u (a) := (f a).le_u
  have few (a) : kk ≤ 2 ^ u a := (f a).areas.trans (pow (Nat.div_le_self ..))
  have base (a) : 2 ^ u a ≤ (2 ^ (u a / 2)) ^ 3 := (pow (by have := le_u a; omega)).trans_eq (pow_mul ..)
  have names (a) {i : ℕ} (h : 3 * i ≤ kk) :
      (2 ^ u a) ^ i ≤ Nat.card ((Sig.codes ht kk (u a / 2)).Area → (Sig.codes ht kk (u a / 2)).Chunk) := by
    rw [card_names, pow_mul]
    exact (pow_le_pow_mul (base a) i).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) h)
  have chunk (a) {i j : ℕ} (h : i ≤ j) : (2 ^ (u a / 2)) ^ i ≤ (2 ^ u a) ^ j :=
    pow_le_pow (pow (Nat.div_le_self ..)) (Nat.two_pow_pos _) h
  -- Compute the injective maps `Φ` for the generator family.
  have bits : PTime e u := chunks.log2.congr fun _ => Nat.log2_two_pow.symm
  have half : PTime e fun a => u a / 2 := bits.divNat (.const 2)
  have halves : PTime e fun a => 2 ^ (u a / 2) :=
    .powNat (.const 2) half (chunks.pbound.of_le fun _ => pow (Nat.div_le_self ..))
  obtain ⟨Φ, hΦ, frame⟩ := exists_uframe_sig (b := ht) (k := kk) (m := 24) (by omega) half halves hσ.nodes hJ (.fin hx)
    (.fin (chunks.two_pow_mul 8)) (fun a => (nodes a).trans (pow (by have := le_u a; omega)))
    (fun a => (cJ a).trans (pow (by have := le_u a; omega)))
    (fun a => (Fintype.card_fin _).trans_le ((cx a).trans (pow (by have := le_u a; omega))))
    (fun a => (Fintype.card_fin _).trans_le (pow (by have := le_u a; omega))) le_kk.2.1 fun a => (f a).areas
  have hm (a) := (frame a).2.1
  have len (a) := (frame a).2.2.2
  have hN (a) := Fintype.card_fin (N a)
  have coords (a) : 10 * l a ≤ N a := by simpa using (meets a .all ∅ (by simp) (by simp)).trans (card_le_univ _)
  -- The configurations of both palettes are small.
  have small (i a) : (world nK i (ids a) (σ a)).Small (levelAt (D a)) 1 (u a) :=
    ⟨⟨(hC a).area.trans (few a), (hC a).cell.trans_le (few a), (hC a).region, (hC a).chunk, (hC a).part, (hC a).plain⟩,
      Nat.card_eq_fintype_card.trans_le (nodes a), (f a).slots,
      (Nat.le_add_left ..).trans ((hc.seeds _ _ (by have := le_u a; omega)).trans (f a).tables)⟩
  have points' : PBound e fun a => 2 ^ Fintype.card (Fin (N a)) := points.of_le fun a => pow (hN a).le
  have depth : PTime e fun a => depthAt (D a) := (PTime.const _).addNat hD
  -- Theorem 27.20(b), for the palette `i`: if the data are hard, any two standard noise designs are invariant under
  -- shifts.
  have shifts (i) : UShifts e (fun a => world nK i (ids a) (σ a)) (fun a => levelAt (D a)) (fun a => (2 ^ u a) ^ aa)
      (fun a => (2 ^ u a) ^ bb) (fun a => seedBound cc ht (levelAt (D a)) (nb * u a)) fun a s ε => ∃ S : ℕ,
        2 ^ (c * N a) ≤ S ∧
        PadsAndRows (σ a) (J a) (Fin (x a)) (Fin (2 ^ (8 * u a))) (lam a) (4 * (kk * u a)) (S ^ 3) (1 / S ^ 3) ∧
        (∀ Sr : Sources _ ht (Ow ht), (Sr.cutLaw (Φ a) (lam a) (Λ a) (top a)).Holds (S ^ 3) (1 / S ^ 3)) ∧
        HardCircuit (Γ a) (4 ^ N a) (S ^ 3) (1 / S ^ 3) ∧ s = S + 2 ^ N a * (8 * (c * u a * (D a + 1)) + 3) ∧
        ε = 2 ^ ((2 * R + 1 + ht + 52) * N a) * (1 / S ^ 3) := fun A hA sized b => by
    choose me levels legs cells using sized
    -- Complete the two designs to an associated setting `𝕋`.
    obtain ⟨T, law⟩ := (uSources_sig halves (.const i) (hA !b).me).exists_terms hΦ hσ hΛ lam top
    let 𝕋 (a) := setting (Φ a) (lam a) (Λ a) (top a) (A (!b) a) (A b a) (T a) (Fin (Γ a).v) (Fin (Γ a).r)
      (Fin (Γ a).w₀) (Fin (Γ a).w₁) (Γ a).κ (Γ a).π (depthAt (D a)) (Γ a).v₀
      (fun n => expDebt cc aa bb (min n R) * u a) Fin.val
    let _ (a) : (𝕋 a).IsCoded := by unfold 𝕋; infer_instance
    have graded (a) : (𝕋 a).Graded := graded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((me b a).trans ((Bool.not_not b).symm.trans (congrArg _ (me _ a).symm))) (levels _ a)
      (Nat.add_pos_left (Nat.succ_pos _) _) (rich a)
    -- The setting is small.
    have le_M (a) := (fits a).size.trans (f a).size
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := le_cc
    have hs (a) : (𝕋 a).Small 1 (u a) aa bb cc :=
      have := le_M a
      { toBounded := .of_graded (graded a) c₁ c₂ c₃ c₄ c₅ c₆ fun _ _ =>
          (congrArg (fun m => (ht + 1) * (14 * m + 7)) (hm a)).trans_le c₇
        A := (levels _ a).symm ▸ small i a
        B := (levels _ a).symm ▸ small i a
        level := (f a).level
        ids := (f a).ids
        consts := (f a).consts
        kind := (f a).kind
        V := (Fintype.card_fin _).trans_le (by omega)
        W₀ := (Fintype.card_fin _).trans_le (by omega)
        W₁ := (Fintype.card_fin _).trans_le (by omega)
        J := cJ a
        Pb := (Fintype.card_fin _).trans_le (by omega)
        π := show (Γ a).π ≤ _ by omega
        cmp := by simpa only [𝕋, Fintype.card_fun, Fintype.card_fin] using chunk a ((len a).trans_le c₈)
        nLegA := (legs _ a).le
        nLegB := (legs _ a).le
        nHA e := (congrFun (cells _ a) e).le
        nHB e := (congrFun (cells _ a) e).le
        word n hn := (congrArg (expDebt cc aa bb · * u a) (min_eq_left hn)).le }
    clear c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
    -- It is computable, and so is a naming for it.
    have words : PTime (ext e fun _ => ℕ) fun q => 2 ^ (expDebt cc aa bb (min q.2 R) * u q.1) :=
      .constCases (I := Fin (R + 1)) (i := fun q => ⟨min q.2 R, Nat.lt_succ_of_le (min_le_right ..)⟩)
        (f := fun n (q : Σ _, ℕ) => 2 ^ (expDebt cc aa bb n * u q.1)) (fun _ => (chunks.two_pow_mul _).weaken)
        (PTime.var.minNat (.const R))
    have computed : USetting e 𝕋 := uSetting_setting hΦ hσ hΛ halves (.const i) (hA !b) (hA b) law
      ⟨cc, fun a => ⟨1, (hs a).toBounded⟩⟩ words (.listing_fin hΓ.v.weaken .var) (.fin hΓ.w₀) (.fin hΓ.w₁)
      depth hΓ.v₀ (.lam (.fin hΓ.v) .var)
    obtain ⟨nm, ledger, named⟩ := computed.exists_named hs (.const (.inl none)) (fun _ => tyNum ht)
      (PTime.of_finite (e := e) (tyNum ht))
      (fun _ => cell_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => le_rfl) (fun a => (legs _ a).ge)
      (fun a n hn => (congrArg (expDebt cc aa bb · * u a) (min_eq_left hn)).ge)
      fun a => names a ((Nat.le_add_right ..).trans le_kk.1)
    -- The reduction gives the spaces `V` of the aggregates, once the counts for the noise factors are checked.
    obtain ⟨ι, _, _, V, listed, span, main⟩ := exists_computable_aggregate_spaces
      (T := fun a => ⟨⟨𝕋 a, nm a⟩, painted .., graded a, named a⟩)
      (Γ := fun a => ⟨(Γ a).labels, (Γ a).e₀, (Γ a).out, (Γ a).pad, (Γ a).d, (Γ a).top, (Γ a).v₀⟩) (m := fun _ => 24)
      ledger ⟨hΓ.labels, hΓ.pad, (hΓ.out.weaken.app _ _ PTime.var.fst).app _ _ PTime.var.snd, hΓ.v₀⟩
      (uTools_tools hΦ hσ hΛ (hA b).me) (.const ee) points' hs
      (fun a =>
        { base := (base a).trans_eq (by rw [card_chunk])
          le := le_rfl
          depth := by
            rw [card_chunk]
            refine ((stacks_le (SlotW.card_le.trans ?_) hc.gates).trans ((circuits a).trans (base a))).trans
              (Nat.pow_le_pow_right (Nat.two_pow_pos _) three_le_ee)
            have := (fits a).size
            simp only [𝕋, Fintype.card_fin]
            gcongr
            omega
          words _ := (hm a).le
          coords := by convert (f a).coords.trans ((coords a).trans_eq (hN a).symm) using 4 })
      (fun a => ⟨(add_comm ..).trans_le (Nat.add_le_add (Nat.le_add_left ..) (fits a).depth), Nat.le_add_right ..⟩)
      (fun a => ⟨Fin.val_injective, fun j => (j.2.trans_le (show (Γ a).v ≤ 2 ^ u a by have := le_M a; omega)).trans_le
        ((Nat.le_self_pow (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) three_le_ee)).ne' _).trans
          (congrFun (cells _ a) _).ge), mid a⟩)
      (fun a => good_tools _ _ _ (top a) _)
      (fun a => ((congrArg (· ^ _) card_chunk).trans_le (chunk a le_rfl)).trans (congrFun (cells _ a) _).ge)
      fun a => ((Nat.le_add_left ..).trans le_kk.1).trans card_area.ge
    refine ⟨ι, _, _, V, listed, span, fun a => ⟨by convert (main a).1 using 2 <;> rfl, ?_⟩⟩
    -- Hard data satisfy its hypotheses, and its distinguishers have size at most S³.
    rintro _ _ ⟨S, level, tree, cut, hard, rfl, rfl⟩
    have above {i : ℕ} (h : i ≤ c) : 2 ^ (i * N a) ≤ S := (pow (Nat.mul_le_mul_right _ h)).trans level
    have rows (d) (hd : d ≤ (σ a).last) : RowsHold ((σ a).padTree (J a) d (lam a)) (Fin (x a)) (Fin (2 ^ (8 * u a)))
        (4 * (kk * u a)) (S ^ 3) (1 / S ^ 3) := by
      refine ⟨le_trans ?_ ((chunk a (i := 7 * (Φ a).m + 3) le_rfl).trans ((pow_mul ..).ge.trans (pow ?_))),
        tree.rows d hd⟩
      · simpa only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] using
          (((fallAt (Φ a) (lam a) (Λ a) (.free false)).treeCommon d).option (Φ a).tag).card_le
      · rw [hm, mul_comm]
        exact (Nat.mul_le_mul_right _ le_kk.2.2.2.2.2).trans (Nat.le_mul_of_pos_left _ (by decide))
    have le_c := (f a).le_c
    have := le_u a
    have := (f a).le_l
    have := coords a
    have main := (main a).2 (4 * (kk * u a)) (S ^ 3) (S + 2 ^ N a * (8 * (c * u a * (D a + 1)) + 3)) _ (by positivity)
      ⟨(cut _).withTerms (T a), fun _ _ => ⟨_, tree.pad _ le_rfl⟩, fun _ _ => rows _ le_rfl,
        fun _ _ _ _ => rows _ ((Λ a).dep_le _), ⟨_, tree.pad _ le_rfl⟩, ⟨_, tree.pad _ (σ a).mid_le_last⟩,
        fun _ => ⟨_, tree.pad _ le_rfl⟩, fun _ _ _ => rows _ ((Λ a).dep_le _)⟩
      (by rw [Setting.n, hN, pow_mul 2 2]; exact hard.pads) hard.hints (by
        rw [Setting.n, hN]
        exact reduction_size_le_cube (pow (by omega)) ((f a).tables.trans (pow (by omega)))
          ((pow_mul' ..).ge.trans (above (by omega))) (above (by omega)))
    rw [Setting.n, hN] at main
    convert main using 6
  -- Invariance under shifts for both palettes gives the noise system.
  have world (i) := uWorld_sig (nK := nK) halves hσ (.const i) hids
  refine ((uExtras_sig halves hσ hids).exists_uBlockSystem (world false) (world true)
    (fun a => extras_co nK (ids a) (σ a) (ids a)) (fun a => extras_row nK (ids a) (σ a) (ids a)) (fun _ => rfl) points'
    (depth.succ.addNat (.const _)) (chunks.powConst aa) (chunks.powConst bb) (listed_names_sig halves) (shifts false)
    (shifts true) (small false) (m := u) (fun a => ?_) (fun a => names a le_kk.2.2.2.2.1) meets
    (fun a => (dim a).trans_eq (congrArg _ (hN a).symm)) (fun a => hc.seeds _ _ (by have := le_u a; omega))
    (fun a => (f a).tables) fun a => by have := le_u a; have := (f a).le_l; omega).imp
    fun d ⟨s, Z, B, _, computed, good⟩ => ⟨s, Z, B, _, computed, fun a => ⟨(good a).1,
      (good a).2.1.trans (pow (hN a).le), fun S level tree cut hard => ?_⟩⟩
  · exact (pow_mul' ..).ge.trans (pow ((Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_left _ (by decide)).trans le_kk.2.2.2.2.1)).trans (wide a)))
  -- The advantage is at most 1/S, because the reduction loses at most a factor S.
  have above {i : ℕ} (h : i ≤ c) : 2 ^ (i * N a) ≤ S := (pow (Nat.mul_le_mul_right _ h)).trans level
  have le_c := (f a).le_c
  have := le_u a
  have := (f a).le_l
  have := coords a
  exact ((good a).2.2 _ S _ ⟨S, level, tree, fun Sr => cut _ Sr ((len a).trans_le le_kk.2.1), hard, rfl, rfl⟩
    (by rw [hN])).mono le_rfl
    (reduction_loss_le_inv (by exact_mod_cast (pow (i := 1) (by omega)).trans (above (i := 1) (by omega)))
      (by exact_mod_cast above hc.loss))

end Pke.WeakPrfs
