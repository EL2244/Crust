import ThreeXors.Compression.NoiseSystem.SecureSystemFromPads

/-! # The sizes at one scale

This file has no algorithms and no security. It checks that a set system and circuits of the right proportions meet the
conditions on sizes in the theorem on invariance under shifts. The constants and the checks are those of Three XORs,
which makes them inside the proof of `exists_uBlockSystem'`. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice.Compression
open Finset Pke Pke.WeakPrfs Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Time Noise
  Pke.IndependentFactors.Shift Sig Pass

variable {nb c u l D M N x : ℕ} {Nd J : Type} [Fintype Nd] [Fintype J] {σ : System Nd (codes ht kk (u / 2)) (Fin N)}
  {ids : Fin (nb * u) → (codes ht kk (u / 2)).Label} {Γ : Circuits (R + 2)}

theorem two_pow_le {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h

theorem half_pow_le {i j : ℕ} (h : i ≤ j) : (2 ^ (u / 2)) ^ i ≤ (2 ^ u) ^ j :=
  pow_le_pow (two_pow_le (Nat.div_le_self ..)) (Nat.two_pow_pos _) h

theorem codes_small (large : Large nb c) (hu : c ≤ u) : (codes ht kk (u / 2)).Small kk 1 u :=
  have cells : c₀ ht < kk := le_kk.2.2.2.1
  have : kk ≤ u / 2 := (Nat.le_div_iff_mul_le two_pos).2 ((mul_comm ..).trans_le
    ((le_add_right (le_add_right (le_add_right (Nat.le_add_right ..)))).trans (large.chunks.trans hu)))
  small_codes le_rfl cells (by omega) ((Nat.mul_le_mul_right _ (cells.le.trans (this.trans
    Nat.lt_two_pow_self.le))).trans ((pow_add ..).ge.trans (two_pow_le (by omega))))

variable (c l D M x J σ ids Γ) in
/-- The set system σ has N coordinates and at most 2^u nodes. Its short terms meet in 10 l coordinates and span a thin
space. The labels `ids` satisfy every short consistent term. The circuits Γ have size M and depth D, small beside u. -/
structure Proportions : Prop where
  large : Large nb c
  depth : c * (D + 1) ≤ u
  circuits : (M + D + 2) ^ (c * (D + 1)) ≤ 2 ^ u
  wide : kk * u ≤ l
  nodes : Fintype.card Nd ≤ 2 ^ u
  indices : Fintype.card J ≤ 2 ^ u
  secrets : x ≤ 2 ^ u
  mid : 0 < σ.mid
  meets : σ.Meets ka (10 * l)
  thin : Module.finrank F2 (σ.space ka) * 2 ^ (9 * l) ≤ 2 ^ N
  rich : ∀ t : Finset (Lit Nd (codes ht kk (u / 2))), NoClash t → #t ≤ nR → ∃ i, ∀ l ∈ t, l.Holds (ids i)
  fits : Γ.Fits M D

variable {i : Bool} (Φ : Quad.Frame Nd J (Fin x) (Fin (2 ^ (8 * u))) (codes ht kk (u / 2)) ht) (lam : ℕ) (Λ : Levels σ)
  (top : Λ.B = ht + 1) {A B : Sys (world nK i ids σ)} (T : ((sources i A.me).cutLaw Φ lam Λ top).Terms)

variable (D A) in
/-- A system of thin spaces has the numbers of levels, legs and helpers that suit circuits of depth D. -/
structure Suits : Prop where
  levels : A.L₀ = levelAt D
  legs : A.nLeg = (2 ^ u) ^ aa
  helpers : A.nH = fun _ => (2 ^ u) ^ bb

variable (A B Γ D) in
/-- The setting of the reduction for the pair A, B and the circuits Γ. -/
abbrev shiftSetting [Nonempty J] : Setting :=
  setting Φ lam Λ top A B T (Fin Γ.v) (Fin Γ.r) (Fin Γ.w₀) (Fin Γ.w₁) Γ.κ Γ.π (depthAt D) Γ.v₀
    (fun n => expDebt cc aa bb (min n R) * u) Fin.val

namespace Proportions
variable (h : Proportions c l D M x J σ ids Γ)
include h

theorem fit : Fit nb c u l D M := h.large.fit h.depth h.circuits h.wide

theorem three_chunks : 2 ^ u ≤ (2 ^ (u / 2)) ^ 3 := (two_pow_le (by have := h.fit.le_u; omega)).trans_eq (pow_mul ..)

theorem names {i : ℕ} (le : 3 * i ≤ kk) :
    (2 ^ u) ^ i ≤ Nat.card ((codes ht kk (u / 2)).Area → (codes ht kk (u / 2)).Chunk) := by
  rw [card_names, pow_mul]
  exact (pow_le_pow_mul h.three_chunks i).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) le)

theorem coords : 10 * l ≤ N := by simpa using (h.meets .all ∅ (by simp) (by simp)).trans (card_le_univ _)

theorem world_small (i : Bool) : (world nK i ids σ).Small (levelAt D) 1 u :=
  have codes := codes_small h.large ((Nat.le_mul_of_pos_right c (Nat.succ_pos _)).trans h.depth)
  have few : kk ≤ 2 ^ u := h.fit.areas.trans (two_pow_le (Nat.div_le_self ..))
  ⟨⟨codes.area.trans few, codes.cell.trans_le few, codes.region, codes.chunk, codes.part, codes.plain⟩,
    Nat.card_eq_fintype_card.trans_le h.nodes, h.fit.slots,
    (Nat.le_add_left ..).trans ((h.large.seeds _ _ (by have := h.fit.le_u; omega)).trans h.fit.tables)⟩

omit h in
/-- The rows and columns of a sharing can be numbered by the indices of a pad. -/
theorem few_rows (hm : Φ.m = 24) (Λ : Levels σ) (d : ℕ) :
    Fintype.card (RowName (σ.padTree J d lam) (Fin x) (Fin (2 ^ (8 * u)))) +
      Fintype.card (RowCol (σ.padTree J d lam) (Fin x) (Fin (2 ^ (8 * u)))) + 1 ≤ 2 ^ (4 * (kk * u)) := by
  refine le_trans ?_ ((half_pow_le (u := u) (i := 7 * Φ.m + 3) le_rfl).trans ((pow_mul ..).ge.trans (two_pow_le ?_)))
  · simpa only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] using
      (((fallAt Φ lam Λ (.free false)).treeCommon d).option Φ.tag).card_le
  · rw [hm, mul_comm]
    exact (Nat.mul_le_mul_right _ le_kk.2.2.2.2.2).trans (Nat.le_mul_of_pos_left _ (by decide))

variable [Nonempty J]

local notation "𝕋" => shiftSetting D Γ Φ lam Λ top A B T

theorem graded (other : B.me = !A.me) (hA : Suits D A) : Setting.Graded 𝕋 :=
  Sig.graded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ other hA.levels (Nat.add_pos_left (Nat.succ_pos _) _) h.rich

/-- All the index sets of the reduction have size 2^O(u). -/
theorem small (hm : Φ.m = 24) (len : Φ.len = frameLen ht 24) (other : B.me = !A.me) (hA : Suits D A) (hB : Suits D B) :
    Setting.Small 𝕋 1 u aa bb cc := by
  have := h.fits.size.trans h.fit.size
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := le_cc
  exact {
    toBounded := .of_graded (h.graded Φ lam Λ top T other hA) c₁ c₂ c₃ c₄ c₅ c₆ fun _ _ =>
      (congrArg (fun m => (ht + 1) * (14 * m + 7)) hm).trans_le c₇
    A := hA.levels.symm ▸ h.world_small i
    B := hB.levels.symm ▸ h.world_small i
    level := h.fit.level
    ids := h.fit.ids
    consts := h.fit.consts
    kind := h.fit.kind
    V := (Fintype.card_fin _).trans_le (by omega)
    W₀ := (Fintype.card_fin _).trans_le (by omega)
    W₁ := (Fintype.card_fin _).trans_le (by omega)
    J := h.indices
    Pb := (Fintype.card_fin _).trans_le (by omega)
    π := show Γ.π ≤ _ by omega
    cmp := by simpa only [Fintype.card_fun, Fintype.card_fin] using half_pow_le (u := u) (len.trans_le c₈)
    nLegA := hA.legs.le
    nLegB := hB.legs.le
    nHA e := (congrFun hA.helpers e).le
    nHB e := (congrFun hB.helpers e).le
    word n hn := (congrArg (expDebt cc aa bb · * u) (min_eq_left hn)).le }

/-- There are enough names for the stacks of wires, and enough coordinates. -/
theorem room (hm : Φ.m = 24) : Setting.Room 𝕋 (tools Φ lam Λ B.me) u aa bb cc ee 24 where
  base := h.three_chunks.trans_eq (by rw [card_chunk])
  le := le_rfl
  depth := by
    rw [card_chunk]
    refine ((stacks_le (SlotW.card_le.trans ?_) h.large.gates).trans (h.circuits.trans h.three_chunks)).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) three_le_ee)
    have := h.fits.size
    simp only [Fintype.card_fin]
    gcongr
    omega
  words _ := hm.le
  coords := by convert h.fit.coords.trans (h.coords.trans_eq (Fintype.card_fin N).symm) using 4

omit [Nonempty J] in
/-- Every hidden bit has a helper of its own. -/
theorem helpers (hB : Suits D B) (b : Bool) : Γ.v ≤ B.nH b :=
  have : Γ.v ≤ 2 ^ u := by have := h.fits.size.trans h.fit.size; omega
  this.trans ((Nat.le_self_pow (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) three_le_ee)).ne' _).trans
    (congrFun hB.helpers _).ge)

end Proportions
end NoAdvice.Compression
