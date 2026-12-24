import MaskedHiding.LeafInverseInstance
import MaskedHiding.LeafWordsSent
import MaskedHiding.EarlyTopPremises
import WrittenTop.TopChainInstance
/-! Closed instances: the hypotheses of the theorems on the two proofs hold together at the sizes of the design. -/
open Finset Classical
set_option exponentiation.threshold 2000
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

section leaf
open LeafRounds

/-- the two shapes (n_a, k, ϱ) of the wallet proof -/
def leafShape (b : Bool) : ℕ × ℕ × ℕ := if b then (39, 1296, 177) else (36, 1392, 187)

theorem leafShape_or (b : Bool) : leafShape b = (39, 1296, 177) ∨ leafShape b = (36, 1392, 187) := by
  cases b <;> simp [leafShape]

/-- The hypotheses of `fed_coins`, with 25 opened points among 51,200 and a statement with two valid witnesses. -/
theorem fed_coins_instance (s : Bool) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K) (_ : Fin 25 × Fin 2048 ↪ F) (_ : Fin 25 ↪ Fin 25 × Fin 2048)
      (x : Fin 8 → K) (h : ℕ → Ans K), (P.na, P.k, P.ϱ) = leafShape s ∧ Nat.card L = 2 ^ 64 ∧ Nat.card K = 2 ^ 128 ∧
      CoinsGood P h ∧ TwoWitnesses P x := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, Z, -, x, cF, cL, cK, e, -, -, v⟩ := leaf_built _ (leafShape_or s)
  obtain ⟨g, h, p⟩ := passing_fed (P := P) cF cK
  exact ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance, P, Z.pF, Z.pts [],
    x, h, e, cL, cK, g h p, v⟩

/-- Each message but the step's takes r + 1 calls.  The hypotheses of `stop_chance_chain`, of the theorems under `LeafC`, and of
`seeded_wi`, `seeded_wi_late`, `seeded_wi_classical` and their long forms on the protocol hold together. -/
theorem leaf_chain_closed (s : Bool) (r : ℕ) (P0 : Type) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K), (P.na, P.k, P.ϱ) = leafShape s ∧ (∃ x, TwoWitnesses P x) ∧
      let Co := (Fin 7 → Bool) × Ans K
      let St := Fin 256 → Bool
      let J := Fin 25 × Fin 2048
      let A := LeafRounds.Col P.shape F L K
      ∀ (xi) (pick : List Co → Fin 25 → Fin 2048) (up up2) (col : (P0 → Co × St) → (Fin 8 → K) → J → A × (Fin 5 → K) → St)
        (oth : (P0 → Co × St) → (Fin 8 → K) → _ → (J → St) → List (LMsg P L (List K) J × K) → _ → (Fin 8 → K) ⊕ K × K × K),
      ∃ (m t : ℕ) (Z : Sched P L J Co (List K) (Fin 25) (Fin (2 ^ 32)) (Fin m) St (Fin 5 → K))
        (c : Chunk (Co × St) Co (Fin (2 ^ 32)) (Fin m) St K)
        (Hs : (P0 → Co × St) → (Fin 8 → K) → Hsh _ (Co × St) (Fin (2 ^ 32)) St ((Fin 8 → K) ⊕ K × K × K) _ _ _ St _)
        (cut : _ → (Fin t → Co × St) → _),
        c.n = ∑ i ∈ range Z.n, (if i = P.q + 24 then 1 else r + 1) ∧
        (Z.xi = xi ∧ (∀ cs t, Z.pts cs t = (t, pick cs t)) ∧ Z.up = up ∧ Z.up2 = up2) ∧
        (∀ H0 x, (Hs H0 x).h = col H0 x ∧ (Hs H0 x).out = id ∧
          ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ c.s + 1 → (Hs H0 x).ab T d ms o = oth H0 x T d ms o) ∧
        Nat.card F = 2 ^ 16 ∧ Nat.card K = 2 ^ 128 ∧ (∀ x, c.Fits (Z.iop x)) ∧ Reads Z c ∧
        LeafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) Hs 51200 ∧
        let I := fun x => c.iop (Z.iop x)
        Cut I cut ∧ (∀ x, (I x).Hyp (1 / 2 ^ 640)) ∧ (∀ H0 x, Mass (I x) (Hs H0 x) (I x).s (1 / 2 ^ 384)) ∧
        (Fintype.card J : ℝ) * (Nat.card St * (1 / 2 ^ 640)) ≤ (51200 : ℕ) * (1 / 2 ^ 384) ∧
        ∀ H0 : P0 → Co × St, under (fun x => (I x).R) (fun _ => I) H0 = I := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, e, v, k⟩ := leaf_chain_instance _ (leafShape_or s)
  refine ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance, P, e, v, ?_⟩
  intro Co St J A xi pick up up2 col oth
  obtain ⟨m, t, Z, c, Hs, cut, fst, n, -, rd, u, hh, h, ct⟩ :=
    k (fun i => if i = P.q + 24 then 1 else r + 1) (fun i => by split_ifs <;> omega) (if_pos rfl) (P0 := P0) (M := List K) (Pf := Unit)
      xi pick up up2 col oth
  let H : P0 → Co × St := fun _ => (⟨fun _ => false, 0⟩, fun _ => false)
  exact ⟨m, t, Z, c, Hs, cut, n, u, hh, h.hF, h.hK, h.fits H, rd, h, (ct H).1,
    fun x => (leaf_chain_premises h H x).1, fun H0 x => (leaf_chain_premises h H0 x).2.2, n_delta h.hD h.hn, fun _ => rfl⟩

/-- Each message but the step's takes two calls, and there are 2^1335 points under other tags.  The hypotheses of `inverse_leaf_chain`
and of `sim_formats_long_whole` on the protocol hold together, with those of `stop_chance_chain`. -/
theorem inverse_leaf_closed (s : Bool) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K), (P.na, P.k, P.ϱ) = leafShape s ∧ (∃ x, TwoWitnesses P x) ∧
      let Co := (Fin 7 → Bool) × Ans K
      let St := Fin 256 → Bool
      let Un := (Fin 7 → Bool) × St × (Fin 313 → Bool)
      let Wd := (Fin 8 → K) ⊕ K × K × K
      let J := Fin 25 × Fin 2048
      let A := LeafRounds.Col P.shape F L K
      let P0 := Fin 1335 → Bool
      ∀ (xi) (pick : List Co → Fin 25 → Fin 2048) (up up2) (col : (P0 → Ans K × Un) → (Fin 8 → K) → J → A × (Fin 5 → K) → St)
        (oth : (P0 → Ans K × Un) → (Fin 8 → K) → _ → (J → St) → List (LMsg P L (List K) J × K) → _ → Wd),
      ∃ (Z : Sched P L J Co (List K) (Fin 25) (Fin (2 ^ 32)) (Fin (2 ^ 16)) St (Fin 5 → K))
        (c : Chunk (Ans K × Un) Co (Fin (2 ^ 32)) (Fin (2 ^ 16)) St K)
        (Hs : (P0 → Ans K × Un) → (Fin 8 → K) → Hsh _ (Ans K × Un) (Fin (2 ^ 32)) St Wd _ _ _ St _)
        (cut : _ → (Fin (2 ^ 16) → Ans K) × Unit → _) (ps : Ans K × Un → Prop),
        c.n = ∑ i ∈ range Z.n, (if i = P.q + 24 then 1 else 2) ∧ Reads Z c ∧
        (Z.xi = xi ∧ (∀ cs t, Z.pts cs t = (t, pick cs t)) ∧ Z.up = up ∧ Z.up2 = up2) ∧
        (∀ H0 x, (Hs H0 x).h = col H0 x ∧ (Hs H0 x).out = id ∧
          ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ c.s + 1 → (Hs H0 x).ab T d ms o = oth H0 x T d ms o) ∧
        LeafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) Hs 51200 ∧
        SpongeSizes P0 (Ans K) Un (Fin (2 ^ 32)) (Fin (2 ^ 16)) St Wd St St (Fin (2 ^ 16)) ∧
        (∀ H0 x, c.Alone (Hs H0 x) c.s fun m => .inr (m.elim Prod.snd 0)) ∧ 2 ^ 1592 ≤ Nat.card {y // ps y} ∧
        (Fintype.card J : ℝ) * (Nat.card St * (1 / 2 ^ 640)) ≤ (51200 : ℕ) * (1 / 2 ^ 384) ∧
        ∀ H0 : P0 → Ans K × Un, let I := leafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) H0
          Cut I cut ∧ ∀ x, (I x).ps = ps ∧ (I x).Hyp (1 / 2 ^ 640) ∧ Mass (I x) (Hs H0 x) (I x).s (1 / 2 ^ 384) := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, e, v, k⟩ := inverse_leaf_instance _ (leafShape_or s)
  refine ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance, P, e, v, ?_⟩
  intro Co St Un Wd J A P0 xi pick up up2 col oth
  obtain ⟨Z, c, Hs, cut, n, rd, u, hh, h, z, al, ps, many, ct⟩ :=
    k (fun i => if i = P.q + 24 then 1 else 2) (fun i => by split_ifs <;> omega) (if_pos rfl)
      ((sum_le_card_nsmul _ _ 2 fun i _ => by split_ifs <;> omega).trans (by simp)) (P0 := P0) (M := List K)
      (by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]) inferInstance
      xi pick up up2 col oth
  exact ⟨Z, c, Hs, cut, ps, n, rd, u, hh, h, z, al, many, n_delta h.hD h.hn, fun H0 => ⟨(ct H0).2, fun x =>
    ⟨(ct H0).1 x, (leaf_chain_premises h H0 x).1, (leaf_chain_premises h H0 x).2.2⟩⟩⟩
end leaf

section top
open Top
/-- A toy program for the abstract block proof: its last five messages, the earlier challenges fixed, a column for each point of E.  All hypotheses of `early_one_law` and `top_premises`
hold.  The inputs (a, 0) are valid, with different tables, and no other input is.  Some run passes to the end and opens 63 columns. -/
theorem top_fits_instance : ∃ (E K : Type) (_ : Field E) (_ : Field K) (_ : Finite E) (_ : Finite K)
    (_ : Algebra (ZMod 2) E) (_ : Algebra E K) (_ : Algebra (ZMod 2) K) (_ : IsScalarTower (ZMod 2) E K),
    let s := topShape Unit Unit Unit Unit Unit Unit
    let A := (Ro s → E) × K
    ∃ (P : Top.Prog s E K (E × K)) (Y : Early P K (TM s E K E))
      (I : Iop (E × K) (Top.Mask s E K) (TM s E K E) K Unit (Fin 4) K E A (Fin 5 → K)) (_ : Fits P Y I) (e : Fin 4 ↪ Fin 14),
      (∃ c evJ pts h1 h2 h3 u0 z1 τ ϖ, Y = tail P c e evJ pts h1 h2 h3 ∧ I = tailI P c e evJ pts h1 h2 h3 u0 z1 τ ϖ) ∧
      Nat.card E = 2 ^ 32 ∧ Nat.card K = 2 ^ 128 ∧ P.Rd ∧ Universal I.key ∧ (∀ v, I.salt.w v ≤ 1 / 2 ^ 640) ∧
      I.s < I.n ∧ (∀ i < I.n, ∀ j < I.n, I.num i = I.num j → i = j) ∧ (∀ cs, cs.length = I.s → I.pass cs = I.ps) ∧ I.s = 1 + 1 ∧
      (∀ h : E → A × (Fin 5 → K) → Fin 256 → Bool, Absorbs (Nn := Unit) P Y
        ⟨h, (0 : K), fun _ _ ms _ i => ms.head?.elim 0 fun m => m.1.2 (e i), id⟩ 1 e) ∧
      (∀ cs y, I.pass cs y) ∧ (∀ st, ((unif K).Pr fun y => I.nxt y = st) ≤ 1 / 2 ^ 128) ∧
      (∀ u, (I.R u ↔ u.2 = 0) ∧ ((∀ cs, Complete P (Y.co cs) u) ↔ u.2 = 0)) ∧
      (∀ u x ρ, tab P u x ρ (.inr (.inr (.inr ()))) = u.1) ∧
      ∃ cs, cs.length = I.n ∧ I.InP cs ∧ Y.Ps cs ∧ Y.stage cs = 5 ∧ Nat.card (Y.Pt cs) = 63 := by
  obtain ⟨E, K, _, _, _, _, _, _, _, _, P, c0, -, hE, hK, hR, ⟨h1, hz, h2, h3, -⟩, hC, ht⟩ := top_instance
  refine ⟨E, K, _, _, inferInstance, inferInstance, _, _, _, inferInstance, ?_⟩
  intro s A
  have := Fintype.ofFinite E
  obtain ⟨pt⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 63) (β := E)
    (by rw [← Nat.card_eq_fintype_card (α := E), hE]; simp)
  let idx : Low ≃ Fin 1024 := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨k, hk⟩ := (early_test_failure hE hK (fun n => Polynomial.X ^ n) (fun n => ⟨Polynomial.monic_X_pow n, by simp⟩) idx (m := 0)
    (by omega) default 0 (ret ()) (fun _ => 63) (fun _ => le_rfl) (fun _ => pt) fun _ => pt.injective).2.2 ()
  let c : Top.Coins s E K (E × K) :=
    {c0 with pw := fun j => Sum.elim (pinW (0 : Fin 2 → E) (k.1 j)) fun _ => 1, ηs := fun j => (k.1 j).2.2}
  let evJ : E → Pl s → E := fun j => Sum.elim (fun l => (Polynomial.X ^ (idx l).val).eval j) 1
  have h4 : Top.T4 c fun i => evJ (pt i) := by
    have := hk.2.2.2
    simpa only [Top.T4, T4, c, evJ, Sum.elim_inl, Function.Surjective, Prod.forall, Prod.mk.injEq, funext_iff, Pi.zero_apply,
      mul_comm (Polynomial.eval _ _)] using this
  have t4 : ∀ p : Prop, Top.T4 c fun t : {j // p ∧ j ∈ Set.range pt} => evJ t.1 := fun p => by
    have := T4_comp c _ (fun t : {j // p ∧ j ∈ Set.range pt} => t.2.2.choose)
      (fun a b q => Subtype.ext (by rw [← a.2.2.choose_spec, ← b.2.2.choose_spec]; exact congrArg pt q)) h4
    simpa only [fun t : {j // p ∧ j ∈ Set.range pt} => t.2.2.choose_spec] using this
  obtain ⟨τ, hτ⟩ := exists_universal E (Fin 5 → K) A
  let e : Fin 4 ↪ Fin 14 := Fin.castLEEmb (by omega)
  have f := fun h : E → A × (Fin 5 → K) → Fin 256 → Bool => top_fits P c h1 h2 h3
    (by convert T4_comp c _ Empty.elim (fun a => a.elim) h4 using 1) e evJ (idx.symm 0) (fun j => by simp [evJ])
    (fun _ j => j ∈ Set.range pt) 0 c.z hz τ (unif _) h
  obtain ⟨F⟩ := (f 0).1
  have g : ∀ cs : List K, (3 ≤ cs.length → zT cs = c.z) → go c evJ (fun _ j => j ∈ Set.range pt) cs :=
    fun cs q => ⟨fun l => q l ▸ hz, t4 _⟩
  refine ⟨P, _, _, F, e, ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩, hE, hK, hR, hτ, fun v => ?_, (by omega : 2 < 4), fun i (hi : i < 4) j (hj : j < 4) q => ?_,
    fun _ _ => rfl, rfl, fun h => (f h).2, fun _ _ => trivial, fun st => ?_,
    fun u => ⟨hC u, ⟨fun q => (hC u).mp (q []), fun q _ => (hC u).mpr q⟩⟩, ht, [c.z, c.z, c.z, c.z], rfl,
    ⟨⟨⟨⟨trivial, trivial, g _ (by simp)⟩, trivial, g _ (by simp)⟩, trivial, g _ fun _ => rfl⟩, trivial, g _ fun _ => rfl⟩,
    ⟨le_rfl, g _ fun _ => rfl⟩, rfl, ?_⟩
  · show (unif (Fin 5 → K)).w v ≤ _
    rw [w_unif, Nat.card_fun, hK, Nat.card_fin, ← pow_mul, Nat.cast_pow, one_div]; rfl
  · have := congrArg Fin.val q
    simp only [tailI, Fin.ofNat] at this; omega
  · show ((unif K).Pr fun y => y = st) ≤ _
    rw [Pr_eq, hK, Nat.cast_pow, one_div]; rfl
  · exact (Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Set.range pt)) fun j => and_iff_right rfl)).trans
      ((Nat.card_range_of_injective pt.injective).trans (Nat.card_fin 63))
end top
end MaskedHiding.HidingStatements

namespace TowerProofs.ReferenceVerifier.SmallClient
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel Reproofs Reproofs.Law MaskedHiding MaskedHiding.HidingStatements
attribute [local irreducible] instFintypeQ
/-- The written-out block proof for the small program in its seven formats, one call a message, two valid inputs in each format.  The hypotheses on the protocol in
the long forms for the block proof hold, and at any one table H₀ those of `seeded_wi_top` and `seeded_wi_top_classical`.
An attempt on a uniform table rarely stops. -/
theorem top_chain_closed (P0 : Type) (m m' : ℕ) (up : Fin 7 → List Ans → List (List Q) → List Q → List Q) :
    let St := Fin 256 → Bool
    let Wd := Fin 7 ⊕ Option (Fin 4 → Q)
    ∃ t : Fin 7 → TopB Q (List Q) Ans (List Q) (Fin (2 ^ 32)),
    (∀ g : Fin 7, (t g).toTopA = built ansCoin (·.getD · 0) (·.getD · 0) id (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0)
        (brev 20 33820) (fun _ => (kl (fmt g)).x 0) oneItem 0 [] ∧
      (∃ y0, t g = (t g).toTopA.early (t g).U (t g).D0 (t g).z1 (t g).n 22 (fun y => ground 22 y.1) y0 (t g).pack) ∧
      (t g).toTopA.Front (t g).U.n0 ∧ (t g).n = (t g).U.n0 + 2 + m + m' ∧ (t g).U.up = up g ∧ ∃ W W', (t g).R W ∧ (t g).R W' ∧ W ≠ W') ∧
    ∀ (col : (P0 → Ans × St) → ∀ x, (t x).J → (t x).A × (Fin 5 → Q) → St)
      (oth : (P0 → Ans × St) → ∀ x, ((t x).J → St) → List ((t x).M × Unit) → Fin 4 → Q),
    ∃ (k : ℕ) (c : (P0 → Ans × St) → Fin 7 → Chunk (Ans × St) Ans (Fin (2 ^ 32)) (Fin k) St Unit)
      (Hs : (P0 → Ans × St) → ∀ x, Hsh ((t x).M × Unit) (Ans × St) (Fin (2 ^ 32)) St Wd (t x).J (t x).A (Fin 5 → Q) St
        (Σ x, Rcd ((t x).M × Unit) (Ans × St) (Fin (2 ^ 32)) (t x).J (t x).A (Fin 5 → Q) St))
      (cut : ∀ x, TopDraw t × TopSalts t → _),
      (∀ H0 x, (c H0 x).n = ∑ _i ∈ range (t x).n, 1 ∧ (Hs H0 x).h = col H0 x ∧ (∀ r, (Hs H0 x).out r = ⟨x, r⟩) ∧
        ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ (c H0 x).s → ms.length ≠ (c H0 x).s + 1 → (Hs H0 x).ab T d ms o = .inr (some (oth H0 x d ms))) ∧
      TopC t c Hs (2 ^ 24) (· = .inr none) ∧
      ∀ H0, let I := topC t c Hs H0
        Cut I cut ∧ ∀ x, (I x).Hyp (1 / 2 ^ 640) ∧ MassTop (I x) (Hs H0 x) ((1 / 2 ^ 256) ^ 2) (1 / 2 ^ 256) ∧
          Sep (I x) (Hs H0 x) (· = .inr none) ∧
          (Fintype.card (t x).J : ℝ) * (Nat.card St * (1 / 2 ^ 640)) ≤ (2 ^ 24 : ℕ) * (1 / 2 ^ 384) ∧
          ∀ w, (((unif _).bind fun O => prv (I x) ⟨(Hs H0 x).h, (Hs H0 x).init, (Hs H0 x).ab, fun a => a.2.2.2.1.length⟩ O w).Pr
            fun a => a.1 < (c H0 x).n) ≤ (t x).n * Real.exp (-256) + 1 / 2 ^ 87 := by
  intro St Wd
  obtain ⟨t, a, k⟩ := top_chain_instance (P0 := P0) m m' up fun _ w i => w (Fin.ofNat _ i.val)
  refine ⟨t, fun g => ?_, fun col oth => ?_⟩
  · obtain ⟨a1, a2, a3, a4, u, ⟨W, w⟩, -⟩ := a g
    refine ⟨a1, a2, a3, a4, u, W false, W true, (w _).1, (w _).1, fun q => ?_⟩
    have := ((w false).2 default false).symm.trans (q ▸ (w true).2 default false)
    simp at this
  · obtain ⟨n, c, Hs, cut, fst, hh, h, ct⟩ := k (fun _ _ => 1) (fun _ _ => one_pos) (fun _ => ⟨rfl, rfl⟩) col oth
    exact ⟨n, c, Hs, cut, hh, h, fun H0 => ⟨(ct H0).1, fun x =>
      ⟨(top_chain_premises h H0 x).1, (top_chain_premises h H0 x).2.2, h.sep H0 x, top_delta h x, (ct H0).2.2 x⟩⟩⟩
end TowerProofs.ReferenceVerifier.SmallClient
