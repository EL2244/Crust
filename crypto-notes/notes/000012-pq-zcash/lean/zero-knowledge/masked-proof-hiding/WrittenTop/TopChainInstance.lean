import WrittenTop.TopChainLayout
import WrittenTop.TopStopChance
import WrittenTop.SmallClientTables
/-! The hypotheses of the block proof's main theorems hold together: in all seven formats, for the small program, with two valid
inputs for one statement, a simulator's table that is not valid for it, and a prover that rarely stops. -/
open Finset Classical
noncomputable section
namespace TowerProofs.ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel Reproofs Reproofs.Law MaskedHiding MaskedHiding.HidingStatements
attribute [local irreducible] instFintypeQ
theorem pack_ex (h : Nat.card (fix Q 32) = 2 ^ 32) : Nonempty ((Fin 33 → Q) ≃+ MkG.ColA (fix Q 32)) := by
  let _ : Algebra (ZMod 2) (fix Q 32) := ZMod.algebra _ 2
  have r : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (n : ℕ), Nat.card V = 2 ^ n → Module.finrank (ZMod 2) V = n := fun V _ _ _ n e => by
    have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [e, Nat.card_zmod] at this; exact (Nat.pow_right_injective le_rfl this).symm
  have q : Nat.card Q = 2 ^ 128 := by rw [Nat.card_eq_fintype_card, card_Q]
  obtain ⟨e⟩ : Nonempty ((Fin 33 → Q) ≃ₗ[ZMod 2] MkG.ColA (fix Q 32)) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, r _ _ h, r _ _ q, sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
  exact ⟨e.toAddEquiv⟩
variable {Msg : Type} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s adv role prod} {s0 : ℕ}
/-- If the format check and the census pass, the early prover at that format meets `TopB.OK`, with Sim on the zero table.  The upper
levels `up` are any functions, and the points are read from the answer to the m-th of their messages. -/
theorem early_ok (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb)
    (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (sz' : p.nv ≤ 21 ∧ p.t ≤ 63 ∧ f.sp = 20) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (pub : Msg → ℕ → ℕ → Q) (L T : Msg → ℕ → Q × Q) (x)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++
      PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ [])).map D.lw) = true)
    {G} (gr : Grinds f p lb G) (up) (pts : (Fin 4096 → Q) → Fin ((p.t + 3) / 4) → Q) (m m' : ℕ) :
    let a := built ansCoin dK un enc f P D lb la q p (brev f.sp s0) (fun x => (kl f).x (pub x)) L T x
    ∃ n0 D0 z1 pack, ∃ lt, let e := a.early ⟨n0, n0 + 2 + m, lt, up, fun cs => pts (cs.headD 0).2⟩ D0 z1 (n0 + 2 + m + m') G (fun y => ground G y.1) ⟨0, fun _ _ => BitVec.getLsbD_zero⟩ pack
      a.Front n0 ∧ e.OK ∧ (∀ α i, ∀ b < 32, Coin.cdQ (D0 α i) b = Coin.cdQ 0 b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        a.P.pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b) ∧
      ∀ {St : Type} (st : St), stopP (unif _) (e.iop st) e.n [] ≤ e.n * Real.exp (-256) + 1 / 2 ^ 87 := by
  intro a
  have ok := top_format (c := ansCoin) dK un h y le_rfl k.1 (h.lv.2.2.2.1.fit (c := ansCoin) le_rfl).2.2.1 hd (fun x => (kl f).x (pub x)) L T x
  obtain ⟨n0, n1, fr, st⟩ := built_stop dK un h y k.1 sz' hd (fun x => (kl f).x (pub x)) L T x gr
  obtain ⟨D0, b0, b1⟩ := bdAS (c := ansCoin) dK un h y.1 le_rfl k pub T x _ t 0 (fun _ => zero_mem _) fun _ _ => rfl
  obtain ⟨pack⟩ := pack_ex (card32 ok.1.tf.1 ok.1.tf.2.1 ok.1.tf.2.2.1 ok.1.tf.2.2.2.1)
  exact ⟨n0, D0, Q.of 2, pack, by omega, fr, ⟨ok, b0, (by decide : Q.of 2 ≠ 0 ∧ Q.of 2 ≠ 1), ⟨n1, by show n0 < n0 + 2 + m + m'; omega⟩, fun _ e => (e (by show n0 - 1 + 1 = n0; omega)).elim, fun _ e => e⟩, b1,
    fun s => st _ pts rfl (by show _ < n0 + 2 + m; omega) (fun _ _ => rfl) _ _ _ _ _ s (by show n0 + 2 + m ≤ n0 + 2 + m + m'; omega)⟩
namespace SmallClient
attribute [local irreducible] PadCensus.cenB
theorem grinds : ∀ g < 7, Grinds (fmt g) (cert0 g 0) 11 22 := by unfold Grinds; decide +kernel
/-- The seven formats, the small program and a list with one item.  An answer is (ground bits, 4096 words, 256 bits of state); every message takes
b calls; the upper levels, the choice of points, the column hash and the other absorbed words are arbitrary.  Then the hypotheses of `wi_top_chain`,
`seeded_pattern_top_chain`, `seeded_quantum_top_chain` and `extraction_long` on the chain hold.  Two inputs with different live bits are valid.  Sim's table
vanishes off the mask and product words, and is not valid.  On a uniform table an attempt stops with chance at most n exp(-256) + 2^-87. -/
theorem top_chain_instance {P0 : Type} (m m' : ℕ) (up : Fin 7 → List Ans → List (List Q) → List Q → List Q)
    (pts : ∀ g : Fin 7, (Fin 4096 → Q) → Fin (((cert0 g 0).t + 3) / 4) → Q) :
    ∃ t : Fin 7 → TopB Q (List Q) Ans (List Q) (Fin (2 ^ 32)),
    (∀ g : Fin 7, (t g).toTopA = built ansCoin (·.getD · 0) (·.getD · 0) id (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820)
        (fun _ => (kl (fmt g)).x 0) oneItem 0 [] ∧
      (∃ y0, t g = (t g).toTopA.early (t g).U (t g).D0 (t g).z1 (t g).n 22 (fun y => ground 22 y.1) y0 (t g).pack) ∧
      (t g).toTopA.Front (t g).U.n0 ∧ (t g).n = (t g).U.n0 + 2 + m + m' ∧ (t g).U.up = up g ∧
      (∃ W : Bool → (t g).W, ∀ b, (t g).R (W b) ∧ ∀ α b', Coin.cdQ (W b α (64 * seg g b')) 0 = if b' = b then 1 else 0) ∧
      (∀ α i, ∀ b < 32, Coin.cdQ ((t g).D0 α i) b = Coin.cdQ 0 b ∨ Free g i b) ∧ ¬ (t g).R (t g).D0) ∧
    ∀ b : Fin 7 → ℕ → ℕ, (∀ x i, 0 < b x i) → (∀ x, b x ((t x).U.n0 - 1) = 1 ∧ b x (t x).U.n0 = 1) →
    let St := Fin 256 → Bool
    let Wd := Fin 7 ⊕ Option (Fin 4 → Q)
    let Rc := Σ x, Rcd ((t x).M × Unit) (Ans × St) (Fin (2 ^ 32)) (t x).J (t x).A (Fin 5 → Q) St
    ∀ (col : (P0 → Ans × St) → ∀ x, (t x).J → (t x).A × (Fin 5 → Q) → St) (oth : (P0 → Ans × St) → ∀ x, ((t x).J → St) → List ((t x).M × Unit) → Fin 4 → Q),
    ∃ (k : ℕ) (c : (P0 → Ans × St) → Fin 7 → Chunk (Ans × St) Ans (Fin (2 ^ 32)) (Fin k) St Unit)
      (Hs : (P0 → Ans × St) → ∀ x, Hsh ((t x).M × Unit) (Ans × St) (Fin (2 ^ 32)) St Wd (t x).J (t x).A (Fin 5 → Q) St Rc)
      (cut : ∀ x, TopDraw t × TopSalts t → _) (fst : _),
      (∀ H0 x, (c H0 x).n = ∑ i ∈ range (t x).n, b x i ∧ (Hs H0 x).h = col H0 x ∧ (∀ r, (Hs H0 x).out r = ⟨x, r⟩) ∧
        ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ (c H0 x).s → ms.length ≠ (c H0 x).s + 1 → (Hs H0 x).ab T d ms o = .inr (some (oth H0 x d ms))) ∧
      TopC t c Hs (2 ^ 24) (· = .inr none) ∧
      ∀ H0, Cut (topC t c Hs H0) cut ∧ (∀ {Pf : Type} (Vf : _ → Fin 7 → Pf → _), (∀ H0 x π, (Vf H0 x π).words [] = .inl x) →
        Chains (topC t c Hs H0) Hs Vf Prod.snd (fun _ x => x) fst) ∧ ∀ x w,
        (((unif _).bind fun O => prv (topC t c Hs H0 x) ⟨(Hs H0 x).h, (Hs H0 x).init, (Hs H0 x).ab, fun a => a.2.2.2.1.length⟩ O w).Pr fun a => a.1 < (c H0 x).n)
          ≤ (t x).n * Real.exp (-256) + 1 / 2 ^ 87 := by
  have e := fun g : Fin 7 => early_ok (·.getD · 0) (·.getD · 0) (good g.2 0) (sides g.2).1 (sides g.2).2.1 (sides g.2).2.2.1 (enc := id) (fun _ => rfl) 0 oneItem 0 ([] : List Q)
    (census g.2) (grinds g g.2) (up g) (pts g) m m'
  choose n0 D0 z1 pack lt fn ok fr st using e
  refine ⟨fun g => (built ansCoin (·.getD · 0) (·.getD · 0) id (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820)
      (fun _ => (kl (fmt g)).x 0) oneItem 0 []).early ⟨n0 g, n0 g + 2 + m, lt g, up g, fun cs => pts g (cs.headD 0).2⟩ (D0 g) (z1 g) (n0 g + 2 + m + m') 22
      (fun y => ground 22 y.1) ⟨0, fun _ _ => BitVec.getLsbD_zero⟩ (pack g), fun g => ⟨rfl, ⟨_, rfl⟩, fn g, rfl, rfl, ?_, fr g,
      fun r => zero_not_hon (c := ansCoin) _ _ g.2 le_rfl id 0 0 [] _ (fr g 0) (r.hon 0)⟩, fun b hb b1 => ?_⟩
  · have := fun b => bdS (Msg := List Q) (c := ansCoin) (dK := (·.getD · 0)) (·.getD · 0) (good g.2 0) (sides g.2).1.1 le_rfl (sides g.2).2.1 0 oneItem 0 ([] : List Q) _ (census g.2) (table g b)
      (table_hon (c := ansCoin) _ _ g.2 le_rfl id 0 [] b) fun i l => if_neg fun e => by have := (seg_lt g g.2 b).1; omega
    choose W w1 w2 using this
    refine ⟨W, fun b => ⟨w1 b, fun α b' => ((w2 b α _ 0 (by omega)).resolve_right ?_).trans ?_⟩⟩
    · have := not_free (g := g) (s := 939 + b'.toNat) (b := 0) (Nat.two_pow_pos _) (by cases b' <;> simp) (show 0 < 64 by omega)
      rwa [zero_add, ← add_assoc] at this
    · rw [table_cd (c := ansCoin) g.2 le_rfl b _ 0 (by omega)]
      refine if_congr ⟨fun e => ?_, fun e => ⟨e ▸ rfl, rfl⟩⟩ rfl rfl
      have := (blk_inj (in9_lt _) (in9_lt _) (Nat.two_pow_pos g) (Nat.two_pow_pos g) (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by omega) e.1))).1
      revert this; cases b <;> cases b' <;> decide
  · intro St Wd Rc col oth
    obtain ⟨k, c, Hs, cut, fst, a1, a2, a3⟩ := top_chain_layout (P0 := P0) _ (by rw [Nat.card_eq_fintype_card, card_Q]) ok (n := 2 ^ 24)
      (fun g => (le_of_eq (good g.2 0).lv.2.2.2.1.2.2.2.2.1.symm).trans (sides g.2).2.2.2) id (fun _ => ⟨0, fun _ _ _ => BitVec.getLsbD_zero⟩) b hb b1 col oth
    refine ⟨k, c, Hs, cut, fst, fun H0 x => ⟨(a1 H0 x).1, (a1 H0 x).2.2.2⟩, a2, fun H0 => ⟨(a3 H0).1, (a3 H0).2, fun x w => ?_⟩⟩
    refine (chain_stop _ _ (a2.fits H0 x) (fun j => ⟨0, (a1 H0 x).2.2.1 j _⟩) (Hs H0 x) w).trans (le_trans (le_of_eq ?_) (st x (Hs H0 x).init))
    rw [(a1 H0 x).2.1]; congr 1
    exact ext_E fun f => by rw [E_map, E_unif_prod]; exact E_congr _ fun y => E_const _ (f y)
/-- In each of the seven formats the conditions on the format (`MkG.OK`, `PreOK`, `TZ`) hold together with two valid tables. -/
theorem format_instance {g} (l : g < 7) :
    let a := built ansCoin (·.getD · 0) (·.getD · 0) id (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820)
      (fun _ => (kl (fmt g)).x 0) oneItem 0 []
    a.Z.OK a.N a.pre a.Rel (1 / 2 ^ 132) ∧ a.OK ∧ ∀ b, a.Z.Hon a.N a.dX a.Rel a.Y a.x (table g b) :=
  ⟨mkS_ok (c := ansCoin) _ (good l 0) (sides l).1 le_rfl _ oneItem 0,
    top_format (c := ansCoin) _ _ (good l 0) (sides l).1 le_rfl (sides l).2.1.1 (((good l 0).lv.2.2.2.1.fit (c := ansCoin) le_rfl).2.2.1) (fun _ => rfl) _ oneItem 0 [],
    table_hon (c := ansCoin) _ _ l le_rfl id 0 []⟩
end SmallClient
end TowerProofs.ReferenceVerifier
