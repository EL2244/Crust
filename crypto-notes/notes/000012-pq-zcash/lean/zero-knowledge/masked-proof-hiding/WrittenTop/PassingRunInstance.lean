import WrittenTop.TopChainInstance
import WrittenTop.AnyBuilderModel
/-! Closed instances for the written-out block proof: its side conditions, and a run on challenges that pass all tests. -/
open Finset Classical
noncomputable section
namespace TowerProofs.ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel Reproofs Reproofs.Law MaskedHiding MaskedHiding.HidingStatements
attribute [local irreducible] instFintypeQ
variable {Msg : Type} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- answers with zero ground bits pass all early tests up to the message that opens the columns -/
theorem passing_answers (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) {p0} (k : lzOK f p.k p0)
    (sz' : p.nv ≤ 21 ∧ p.t ≤ 63 ∧ f.sp = 20) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) {G} (gr : Grinds f p lb G) :
    let a := built ansCoin dK un enc f P D lb la q p p0 dX L T x
    ∀ U : MkG.Up a.N, a.Front U.n0 → U.n1 = U.n0 + 2 → (∀ cs cs', U.pts (0 :: cs) = U.pts (0 :: cs')) →
      ∃ cs, cs.length = U.n1 ∧ (∀ c ∈ cs, c.1 = 0) ∧ a.Z.Alive a.N a.dX a.pre a.Y a.x a.enc a.Fq a.Mc a.JR a.p0 U cs := by
  intro a U fr n1 hp
  obtain ⟨s0, e1, e2, e3⟩ := earlyS (c := ansCoin) dK un h y le_rfl k sz' hd dX L T x
  set no := 10 + lg f.nu
  have n0 : U.n0 = s0 + 2 * 20 + 2 * no + 46 := by
    obtain ⟨cc, e⟩ := fr.2
    obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.mp e
    exact (fr.1 _ _ _ _ _ e).symm.trans (e1 _ _ _ _ _ e)
  let w0 := U.pts [0]
  have o := fun g (m : g ≤ 3) => rd_reads (g := g + f.X) (G := G) (by have := gr.1; omega) (· 0)
  have ok := top_format (c := ansCoin) dK un h y le_rfl k (h.lv.2.2.2.1.fit (c := ansCoin) le_rfl).2.2.1 hd dX L T x
  obtain ⟨_, hh⟩ := ok.2.1
  have tot : Tot (fun y : Ans => ground G y.1) (a.Z.front a.N a.dX a.pre a.Y a.x a.enc none 0 0) := by
    have := gr.1
    exact MkG.front_tot ok.1 hh ok.2.2.2.1 o (by simp only [Coin.core, Coin.src]; exact rd_reads' rfl (by omega)) (by exact rd_reads gr.2.1 (· 0))
      (by simp only [Coin.core, lvM, Coin.lv]; exact rd_reads' rfl gr.2.1) (by simp only [Coin.core, Coin.src]; exact rd_reads' rfl (by omega))
      (by simp only [mkS, mkT]; exact rd_reads' rfl gr.1) (by simp only [mkS]; exact rd_reads' rfl gr.2.2.2.1) (by exact rd_reads (g := 2 + f.X) (by omega) (· 0))
      (preS_tot o (rd_reads gr.2.2.1 _))
  have b := e3 (fun _ => (unif (Fin 4096 → Q)).map fun w => (0, w)) w0 fun _ => by rw [Reproofs.map_map]; exact map_id' _
  rw [pi_map (fun _ => unif (Fin 4096 → Q)) fun _ w => ((0, w) : Ans), pi_unif, Pr, E_map] at b
  obtain ⟨z, hz⟩ := not_forall.mp fun n => absurd (((E_congr _ fun z => if_pos (n z)).trans (E_const _ _)).symm.trans_lt b) (by norm_num)
  replace hz := not_not.mp hz
  let cs : List Ans := (List.ofFn fun i : Fin (s0 + 2 * no + 87) => (0, z i.succ)).reverse
  have l : cs.length = s0 + 2 * no + 87 := by simp [cs]
  have c : ∀ i (m : 0 < i) (n : i ≤ s0 + 2 * no + 87), MkG.cfn (0 :: cs) i = (0, z ⟨i, by omega⟩) := fun i m n => by
    rw [(MkG.cfn_cons 0 cs).1 i (l ▸ n)]
    simp only [MkG.cfn, cs, List.reverse_reverse]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_cons, dif_neg (by omega), List.getElem_ofFn]
    exact congrArg (fun j => (0, z j)) (Fin.ext (by simp; omega))
  have g : ∀ i, 0 < i → i ≤ (0 :: cs).length → ground G (MkG.cfn (0 :: cs) i).1 := fun i m n => by
    by_cases e : i ≤ cs.length
    · rw [c i m (l ▸ e)]; exact fun _ _ => BitVec.getLsbD_zero
    · obtain rfl : i = cs.length + 1 := by simp at n; omega
      rw [(MkG.cfn_cons 0 cs).2]; exact fun _ _ => BitVec.getLsbD_zero
  refine ⟨0 :: cs, by simp; omega, fun a m => ?_, e2 U (0 :: cs) n0 (by simp) (tot.run _ _ [] g)
    (fun _ => Option.ne_none_iff_exists'.mpr (rd_reads gr.2.1 (· 0) _ (g _ (by omega) (by simp; omega)))) ?_⟩
  · rcases List.mem_cons.mp m with rfl | m
    · rfl
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp m); rfl
  · rw [show (0 :: cs).length - U.n1 = 0 by simp; omega, List.drop_zero, hp cs [],
      kc_congr (W' := fun i => ansCoin.wd (ex0 z i)) (by omega) fun i m n => by rw [c i m n]; exact congrArg _ (ex0_lt z _).symm]
    exact hz _ _
/-- for any points w0, some challenges carry the front to its end and pass all tests -/
theorem passing_run (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) {p0} (k : lzOK f p.k p0)
    (sz' : p.nv ≤ 21 ∧ p.t ≤ 63 ∧ f.sp = 20) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) {G} (gr : Grinds f p lb G) :
    let a := built ansCoin dK un enc f P D lb la q p p0 dX L T x
    ∀ w0, ∃ cs η X1 X2 o1 b1 o2 F, a.Z.RunU a.N a.dX a.pre a.Y a.x a.enc η 0 0 cs X1 X2 o1 b1 o2 F ∧
      eqT o2.1.1 a.p0 ≠ 0 ∧ MkT.TTests a.Fq a.JR o2 ∧ MkG.T4L a.N a.Fq a.Mc η (a.N.L0.ps w0) := by
  intro a w0
  obtain ⟨n0, -, fr, -⟩ := built_stop dK un h y k sz' hd dX L T x gr
  have ok := top_format (c := ansCoin) dK un h y le_rfl k (h.lv.2.2.2.1.fit (c := ansCoin) le_rfl).2.2.1 hd dX L T x
  obtain ⟨_, hh⟩ := ok.2.1
  obtain ⟨cs, l, -, cc, t, η, o2, -, e, -, -, g0, -, g2, -, g4⟩ :=
    passing_answers dK un h y k sz' hd dX L T x gr ⟨n0, n0 + 2, by omega, fun _ _ _ => [], fun _ => w0⟩ fr rfl fun _ _ => rfl
  obtain ⟨-, X1, X2, o1, b1, F, r0, -⟩ := MkG.front_ex ok.1 hh ok.2.2.1 ok.2.2.2.1 e
  dsimp only at l
  exact ⟨cc, η, X1, X2, o1, b1, o2, F, r0, g0 (by dsimp only; omega), g2 (by dsimp only; omega), g4 (by dsimp only; omega)⟩
namespace SmallClient
/-- the small program in format g, with a list of one item -/
abbrev smallTop (g : Fin 7) : TopA Q (List Q) Ans (List Q) :=
  built ansCoin (·.getD · 0) (·.getD · 0) id (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820)
    (fun _ => (kl (fmt g)).x 0) oneItem 0 []
theorem small_two (g : Fin 7) : let a := smallTop g
    ∃ W W', a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 W ∧ a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 W' ∧ W ≠ W' := by
  obtain ⟨t, a, -⟩ := top_chain_instance (P0 := Empty) 0 0 (fun _ _ _ _ => []) fun _ w i => w (Fin.ofNat 4096 i)
  obtain ⟨e, -, -, -, -, ⟨W, w⟩, -⟩ := a g
  rw [show smallTop g = (t g).toTopA from e.symm]
  refine ⟨W false, W true, (w _).1, (w _).1, fun e => ?_⟩
  have := (w false).2 0 true
  rw [e, (w true).2] at this
  simp at this
/-- The hypotheses of `top_chain_layout` hold for the small program in all seven formats.  Each has two valid inputs, nonces at every call, and
passing answers up to the last message, which opens the columns.  For any column hash, the chain with one call a message shows the whole record and meets `HypWI`. -/
theorem top_ok_instance : ∃ t : Fin 7 → TopB Q (List Q) Ans (List Q) (Fin (2 ^ 32)),
    (∀ g, (t g).toTopA = smallTop g ∧ (t g).OK ∧ (t g).N.L0.c.n ≤ 2 ^ 24 ∧ Nonempty {y // (t g).grd (t g).U.n0 y} ∧
      (∃ W W', (t g).R W ∧ (t g).R W' ∧ W ≠ W') ∧ (∀ i, ∃ ν, (t g).cap i ν) ∧ (t g).n = (t g).U.n1 ∧
      ∃ cs, cs.length = (t g).n ∧ ((t g).iop ()).InP cs) ∧ Nat.card Q = 2 ^ 128 ∧
    let St := Fin 256 → Bool
    ∀ col : ∀ x, (t x).J → (t x).A × (Fin 5 → Q) → St, ∃ (k : ℕ) (c : (Empty → Ans × St) → Fin 7 → Chunk (Ans × St) Ans (Fin (2 ^ 32)) (Fin k) St Unit)
      (Hs : (Empty → Ans × St) → ∀ x, Hsh ((t x).M × Unit) (Ans × St) (Fin (2 ^ 32)) St (Fin 7 ⊕ Option (Fin 4 → Q)) (t x).J (t x).A (Fin 5 → Q) St
        (Σ x, Rcd ((t x).M × Unit) (Ans × St) (Fin (2 ^ 32)) (t x).J (t x).A (Fin 5 → Q) St))
      (cut : ∀ x, TopDraw t × TopSalts t → _), TopC t c Hs (2 ^ 24) (· = .inr none) ∧ ∀ H0, Cut (topC t c Hs H0) cut ∧
        ∀ x, (c H0 x).n = (t x).n ∧ (c H0 x).dec = Prod.fst ∧ (Hs H0 x).h = col x ∧ (∀ r, (Hs H0 x).out r = ⟨x, r⟩) ∧ (topC t c Hs H0 x).HypWI (1 / 2 ^ 640) := by
  have e := fun g : Fin 7 => early_ok (·.getD · 0) (·.getD · 0) (good g.2 0) (sides g.2).1 (sides g.2).2.1 (sides g.2).2.2.1 (enc := id) (fun _ => rfl) 0 oneItem 0 ([] : List Q)
    (census g.2) (grinds g g.2) (fun _ _ _ => []) (fun w i => w (Fin.ofNat 4096 i)) 0 0
  choose n0 D0 z1 pack lt fn ok _ using e
  have q : Nat.card Q = 2 ^ 128 := by rw [Nat.card_eq_fintype_card, card_Q]
  let t : Fin 7 → TopB Q (List Q) Ans (List Q) (Fin (2 ^ 32)) := fun g => (smallTop g).early ⟨n0 g, n0 g + 2 + 0, lt g, fun _ _ _ => [], fun cs i => (cs.headD 0).2 (Fin.ofNat 4096 i)⟩
    (D0 g) (z1 g) (n0 g + 2 + 0 + 0) 22 (fun y => ground 22 y.1) ⟨0, fun _ _ => BitVec.getLsbD_zero⟩ (pack g)
  have hn : ∀ g, (t g).N.L0.c.n ≤ 2 ^ 24 := fun g => (le_of_eq (good g.2 0).lv.2.2.2.1.2.2.2.2.1.symm).trans (sides g.2).2.2.2
  refine ⟨t, fun g => ⟨rfl, ok g, hn g, ⟨(t g).y0⟩, small_two g, fun _ => ⟨0, Nat.two_pow_pos _⟩, rfl, ?_⟩, q, ?_⟩
  · have k := (sides g.2).2.1.1
    rw [(sides g.2).2.2.1.2.2] at k
    have r := passing_answers (Msg := List Q) (·.getD · 0) (·.getD · 0) (good g.2 0) (sides g.2).1 k (sides g.2).2.2.1 (enc := id) (fun _ => rfl)
      (fun _ => (kl (fmt g)).x 0) oneItem 0 [] (grinds g g.2)
    obtain ⟨cs, l, z, a⟩ := r (t g).U (fn g) rfl fun _ _ => rfl
    refine ⟨cs, l, ?_⟩
    clear l
    induction cs with
    | nil => trivial
    | cons y cs ih =>
      refine ⟨ih (fun c m => z c (List.mem_cons_of_mem _ m)) (a.tail (List.suffix_cons _ _)), fun _ => ?_, a⟩
      show ground 22 y.1
      rw [z y List.mem_cons_self]; exact fun _ _ => BitVec.getLsbD_zero
  · intro St col
    obtain ⟨k, c, Hs, cut, _, a, h, i⟩ := top_chain_layout (P0 := Empty) t q ok hn id (fun g => (t g).y0) (fun _ _ => 1) (fun _ _ => one_pos) (fun _ => ⟨rfl, rfl⟩)
      (fun _ => col) fun _ _ _ _ => 0
    exact ⟨k, c, Hs, cut, h, fun H0 => ⟨(i H0).1, fun x => ⟨by simpa using (a H0 x).1, (a H0 x).2.1, (a H0 x).2.2.2.1, (a H0 x).2.2.2.2.1, (top_chain_premises h H0 x).2.1⟩⟩⟩
theorem small_tables (g : Fin 7) : let a := smallTop g
    a.OK ∧ ∃ D D0, a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 D ∧ a.Z.BdA a.N a.dX a.Y a.x a.Fq a.p0 D ∧
      a.Z.BdA a.N a.dX a.Y a.x a.Fq a.p0 D0 ∧ ¬ a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 D0 := by
  obtain ⟨t, a, b⟩ := top_chain_instance (P0 := Empty) 0 0 (fun _ _ _ _ => []) fun _ w i => w (Fin.ofNat 4096 i)
  obtain ⟨k, c, Hs, cut, _, -, h, -⟩ := b (fun _ _ => 1) (fun _ _ => one_pos) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => false) fun _ _ _ _ => 0
  obtain ⟨e, -, -, -, -, ⟨W, w⟩, -, n⟩ := a g
  have B := (w false).1
  rw [show smallTop g = (t g).toTopA from e.symm]
  exact ⟨(h.ok g).fmt, W false, _, B, ⟨B.mem, B.fix, B.pad, B.rab⟩, (h.ok g).zero, n⟩
/-- The hypotheses of `blocksB` hold together in all seven formats, for a valid table and for one that is not valid, and for any points. -/
theorem blocks_instance (g : Fin 7) : let a := smallTop g
    (a.OK ∧ ∃ D D0, a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 D ∧ a.Z.BdA a.N a.dX a.Y a.x a.Fq a.p0 D ∧
      a.Z.BdA a.N a.dX a.Y a.x a.Fq a.p0 D0 ∧ ¬ a.Z.Bd a.N a.dX a.Rel a.Y a.x a.Fq a.p0 D0) ∧ (∃ y : Q, y ≠ 0 ∧ y ≠ 1) ∧
    ∀ w0, ∃ cs η X1 X2 o1 b1 o2 F, a.Z.RunU a.N a.dX a.pre a.Y a.x a.enc η 0 0 cs X1 X2 o1 b1 o2 F ∧
      eqT o2.1.1 a.p0 ≠ 0 ∧ MkT.TTests a.Fq a.JR o2 ∧ MkG.T4L a.N a.Fq a.Mc η (a.N.L0.ps w0) := by
  have k := (sides g.2).2.1.1
  rw [(sides g.2).2.2.1.2.2] at k
  have r := passing_run (·.getD · 0) (·.getD · 0) (good g.2 0) (sides g.2).1 k (sides g.2).2.2.1 (enc := id) (fun _ => rfl)
    (fun _ => (kl (fmt g)).x 0) oneItem 0 ([] : List Q) (grinds g g.2)
  have y : Q.of 2 ≠ 0 ∧ Q.of 2 ≠ 1 := by decide
  exact ⟨small_tables g, ⟨_, y⟩, r⟩
end SmallClient
end TowerProofs.ReferenceVerifier
