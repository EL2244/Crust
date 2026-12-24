import FlatLedger.LedgerGameJoin
import FlatLedger.PrunedValidator
/-! Non-vacuity. Words are trees, h is injective, the 32-byte cut is a small hash. E = 4, lag 1, life 3.
Toy A: a deposit in block 0, spent in block 8 at anchor 6 (index 1, one read, two names).
Toy B: a game that meets all hypotheses of the safety theorem; a cheater mints with probability 1/2 against 1/2 + 36/2^256 + 28/W. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Toy
open Par

inductive Tm where
  | z (n : ℕ)
  | c (a b : Tm)
  deriving DecidableEq
open Tm
def num : Tm → ℕ
  | z n => (n * 7919 + 13) % 2305843009213693951
  | c a b => ((num a + 3) ^ 3 + 31337 * (num b + 5) ^ 5) % 2305843009213693951
def tl : List Tm → Tm
  | [] => z 0
  | a :: l => c a (tl l)
theorem tl_inj : ∀ a b, tl a = tl b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: a, _ :: b, h => by rw [(Tm.c.inj h).1, tl_inj a b (Tm.c.inj h).2]
abbrev Ent := ℕ × ℕ × ℕ
def te (e : Ent) : Tm := c (z e.1) (c (z e.2.1) (z e.2.2))
def fields : Call Tm ℕ Tm ℕ ℕ (List ℕ) Ent ℕ → ℕ × List Tm
  | .vk v => (0, [z v]) | .kd x y => (1, [x, y]) | .ak b k => (2, [z b, k]) | .nk k => (3, [z k]) | .pk a x => (4, [a, x])
  | .ow r p => (5, [z r, p]) | .cm o a j v => (6, [o, z a, z j, z v]) | .k1 k x => (7, [z k, x]) | .k2 k x => (8, [z k, x])
  | .nf k x f => (9, [z k, x, z f]) | .dm s f => (10, [z s, z f]) | .nm y => (11, [y]) | .B t d n => (12, [z t, d, z n])
  | .D p x i => (13, p :: z i :: x.toList) | .fe0 o w k l => (14, [o, z w, z k, z l]) | .fe1 x i => (15, x :: (i.map z).toList)
  | .tx s => (16, [z s.n, z s.vbal.toNat, z (-s.vbal).toNat, tl (s.rest.map z), tl s.outs, tl (s.ents.map te), z s.chg, z s.a])
  | .en d => (17, [z d]) | .ch k e => (18, [z k, e]) | .pd k a => (19, [z k, z a]) | .w1 k n i => (20, [z k, z n, z i])
  | .w2 k n i => (21, [z k, z n, z i]) | .nd f t l r => (22, [z f.toNat, z t, l, r]) | .fl a b d e => (23, [z a, z b, z d, z e])
theorem fields_inj : Function.Injective fields := by
  intro a b h
  cases a <;> cases b <;> simp only [fields, Prod.mk.injEq, List.cons.injEq, Tm.z.injEq, Nat.reduceEqDiff, false_and, true_and,
    and_true] at h
  case D.D _ x _ _ y _ => cases x <;> cases y <;> simp_all
  case fe1.fe1 _ x _ y => cases x <;> cases y <;> simp_all
  case nd.nd x _ _ _ y _ _ _ => cases x <;> cases y <;> simp_all
  case tx.tx s t =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have e4 := List.map_injective_iff.mpr (fun _ _ => Tm.z.inj) (tl_inj _ _ h4)
    have e5 := tl_inj _ _ h5
    have e6 := (List.map_injective_iff (f := te)).mpr (fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all [te]) (tl_inj _ _ h6)
    have e2 : s.vbal = t.vbal := by omega
    cases s; cases t; simp_all
  all_goals simp_all
def hh (x : Call Tm ℕ Tm ℕ ℕ (List ℕ) Ent ℕ) : Tm := c (z (fields x).1) (tl (fields x).2)
theorem hh_inj : Function.Injective hh := fun _ _ h =>
  fields_inj (Prod.ext (Tm.z.inj (Tm.c.inj h).1) (tl_inj _ _ (Tm.c.inj h).2))

@[irreducible] def sgn (vk m : ℕ) : ℕ := vk + m
abbrev P : Par Tm where
  K := ℕ
  Cm := Tm
  VK := ℕ
  Sig := ℕ
  Id := ℕ
  Rest := List ℕ
  Ent := Ent
  Dem := ℕ
  DK := ℕ
  EK := ℕ
  Text := Unit
  Coin := Unit
  h := hh
  cut := id
  c32 := num
  c7 x := num x % 2 ^ 56
  fmt k := 2 * (k % 2 ^ 61) + 1
  top := 2 ^ 63 - 1
  fmt_pos _ := by omega
  fmt_lt _ := by omega
  xor a b := a ^^^ b
  xor_cancel := by simp
  sxor a b := a ^^^ b
  sxor_cancel := by simp
  st k := k + 1
  Ver vk m σ := σ = sgn vk m
  Enc ek m _ := (ek, m.1, m.2.1)
  Dec dk e := if e.1 = dk then some (e.2.1, e.2.2, ()) else none
  dem e := e.2.2
  J := 2
  E := 4
  γ := 1
  Λ := 3
  dE := 2
  dN := 3
  dF := 2
  room := 2
  E_pos := by decide
  lag := by decide
  fitN := by decide
  fitF := by decide
  zero := z 0
  leaf x β := c x (z β)
  X := 4
  X_ge := by decide
  leaf_inj := by simp
  leaf_ne := by simp
  tins := id
  cap _ _ _ := some 2
  ok _ _ := true

def G : Fm P := ⟨fun _ => True, fun s => s.n ≤ 2 ^ 8, fun _ => True, fun _ h => h, fun _ _ _ _ => trivial,
  by decide, by decide, by decide, by decide⟩
theorem ver (a b : ℕ) : P.Ver a b (sgn a b) := rfl
theorem nc (C : List P.Cl) : NC P C := fun _ _ _ _ e => hh_inj e
theorem s1 {C : List P.Cl} (h : ∀ a ∈ C.map hh, ∀ b ∈ C.map hh, P.bits a = P.bits b → a = b) :
    NoColl (fun x => P.bits (P.h x)) C :=
  fun _ ha _ hb e => hh_inj (h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e)
instance (a b : Slot) : Decidable (P.Passes a b) := by unfold Passes; infer_instance
instance (f : P.Form) (i : ℕ) (o : P.Opening) : Decidable (Shows f i o) := by unfold Shows; infer_instance
theorem later {W : Type} {P : Par W} {len len' ch} (V : Valid (P := P) len ch) (h : len ≤ len') : Valid len' ch :=
  ⟨V.sorted, fun x hx => (V.below x hx).trans_le h, V.each, V.names, V.room⟩

def A : P.Acct := ⟨11, z 12, fun u => 20 + u, fun u => 30 + u, fun u => 40 + u, fun u => 40 + u, 50⟩
def r0 : P.Req := ⟨2, -10, [7], 60, 10, 1, 5, fun _ => none, fun _ => .fill (z 61) (0, 0, 62)⟩
def f0 : P.Form := r0.form A (70 + ·) 0 1
def q0 : P.Ports := r0.ports A (70 + ·) 0 (sgn 11 (P.tid (r0.sd A))) 80 81 (82 + ·)
def n0 : P.InR := r0.change A 1
def r1 : P.Req := ⟨2, 0, [], 63, 4, 2, 9, fun i => if i = 1 then some n0 else none, fun _ => .pay (A.pk 1) (A.ek 1) 5 64 () ()⟩
def f1 : P.Form := r1.form A (90 + ·) 6 1
def q1 : P.Ports := r1.ports A (90 + ·) 6 (sgn 11 (P.tid (r1.sd A))) 85 86 (87 + ·)
def V : View P := ⟨9, [(⟨0, f0⟩, q0), (⟨8, f1⟩, q1)], 1, fun _ => A, [(0, r0), (0, r1)], [A.op n0, A.op (r1.change A 1)]⟩

theorem ok0 : r0.Ok := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem ok1 : r1.Ok := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v0 : Valid (P := P) 0 [] := (rep0 0).valid
theorem v1 : Valid (P := P) 8 [⟨0, f0⟩] := later ((valid_ext v0 [f0]).mpr (by decide +kernel)) (by decide)
theorem v2 : Valid V.len V.ch := (valid_ext v1 [f1]).mpr (by decide +kernel)
theorem in1 {i y} (h : r1.ins i = some y) : i = 1 ∧ y = n0 := by
  simp only [r1] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩

theorem toyA : ∃ ws, V.Clean ∧ V.Rng G ∧ V.WitsR ws ∧ NC P (V.all ws) ∧ ¬ V.ShortCol ∧ Shows f1 1 (A.op n0) ∧ P.ix f1.l = 1 ∧ P.pb f1.l = true ∧
    pool V.ch = 8 ∧ (A.scan V.ch).map (·.v) = [9, 5, 3] := by
  obtain ⟨⟨w0, h0, g0, -⟩, t0⟩ := witness_exists v0 (A := A) (r := r0) (l := 0) (fee := 1)
    ⟨ok0, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide, fun _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ h => by cases h⟩ (by decide) (by simp) 11 (z 12) (sgn 11 (P.tid (r0.sd A))) (fun _ _ _ _ => rfl) (ver 11 (P.tid (r0.sd A))) (70 + ·) 80 81 (82 + ·)
  obtain ⟨⟨w1, h1, g1, -⟩, t1⟩ := witness_exists v1 (A := A) (r := r1) (l := 6) (fee := 1)
    ⟨ok1, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide,
      fun _ _ _ h => ⟨0, by rw [(in1 h).2]; decide +kernel⟩, fun _ _ _ _ _ _ h h' _ => (in1 h).1.trans (in1 h').1.symm⟩ (by decide)
    (fun _ _ _ h x hx j sh => by
      rw [(in1 h).2, List.mem_singleton.mp hx] at sh
      exact (by decide +kernel : ∀ j < 2, ¬ Shows f0 j (A.op n0)) j sh.1 sh)
    11 (z 12) (sgn 11 (P.tid (r1.sd A))) (fun _ _ _ _ => rfl) (ver 11 (P.tid (r1.sd A))) (90 + ·) 85 86 (87 + ·)
  have e1 : stmt [⟨0, f0⟩] f1 = stmt V.ch f1 := (stmt_stable [⟨0, f0⟩] [⟨8, f1⟩] f1 (len := 8) (by decide) (by simp)).symm
  have e0 : stmt [] f0 = stmt V.ch f0 := ((stmt_stable [⟨0, f0⟩] [⟨8, f1⟩] f0 (len := 8) (by decide) (by simp)).trans
    (stmt_stable [] [⟨0, f0⟩] f0 (len := 0) (by decide) (by simp))).symm
  rw [← f0, ← q0] at h0 t0
  rw [← f1, ← q1] at h1 t1
  have cl : V.Clean := ⟨v2, ⟨by decide, by decide⟩, by simpa [V] using ⟨t0, t1⟩, by simpa [V] using ⟨ok0, ok1⟩⟩
  have ra : ∀ r : P.Req, r.Ok → (A.op (r.change A 1)).Rng := fun r h => change_rng G h A 1
  replace g0 := g0 G.top (by simp [F, slots]) fun _ _ _ h => by cases h
  replace g1 := g1 G.top (fun g y hy => View.filed_le cl g y (by
    obtain ⟨x, hx, h⟩ := mem_F.mp hy
    exact mem_F.mpr ⟨x, List.mem_singleton.mp hx ▸ List.mem_cons_self, h⟩)) fun _ _ _ h => (in1 h).2 ▸ ra _ ok0
  rw [← f0] at g0
  rw [← f1] at g1
  refine ⟨[w0, w1], cl, ⟨(by decide : ∀ x ∈ V.ch, x.f.sd.n ≤ 2 ^ 8), (by decide : ∀ z ∈ V.lg, (z.2.sd (V.A z.1)).n ≤ 2 ^ 8),
      by simpa [V] using ⟨ra _ ok0, ra _ ok1⟩⟩,
    .cons ⟨e0 ▸ h0, g0⟩ (.cons ⟨e1 ▸ h1, g1⟩ .nil), nc _, fun h => h (s1 (by decide +kernel)), by decide +kernel, by decide, by decide, by decide,
    by decide +kernel⟩

/-- The pruned validator, run: block 0, block 0 again (refused), seven empty blocks, the spend, an undo, an undo that is too deep (refused),
the spend with a failing check (refused), the spend again, and the same spend once more (refused). -/
theorem toyRun : verdicts (St.step 1) P.st0 ([.apply [f0] fun _ => true, .apply [f0] fun _ => true] ++
    List.replicate 7 (.apply [] fun _ => true) ++
    [.apply [f1] fun _ => true, .undo, .undo, .apply [f1] fun _ => false, .apply [f1] fun _ => true, .apply [f1] fun _ => true]) =
    [true, false, true, true, true, true, true, true, true, true, true, false, false, true, false] := by decide +kernel

/-! Toy B -/
def o5 : P.Opening := ⟨z 1, 2, 3, 4, 5, 6, 0⟩
def qB : P.Ports := ⟨fun i => z (10 + i), fun _ => z 0, z 20, 0, fun _ => 0, 0⟩
def fB : P.Form := ⟨⟨2, -1, [7], [z 9], [], 0, P.name (z 20)⟩, 0, 1, o5.cm, fun i => P.name (z (10 + i)), fun _ => 0⟩
def VB : View P := ⟨1, [(⟨0, fB⟩, qB)], 0, fun _ => A, [], [o5]⟩
def JB : Job P := ⟨0, ⟨0, 0, [], 0, 0, 0, 0, fun _ => none, r0.outs⟩, 0, 0, [], [], fun _ t => t, 0, 0, fun _ => 0, 0, z 0, 0⟩
def hS : P.Cl ⊕ (Unit × Unit) ⊕ (Tm × Tm) → Tm
  | .inl x => hh x
  | .inr (.inl _) => z 1
  | .inr (.inr y) => c (c y.1 y.2) (z 0)
theorem hS_inj : Function.Injective hS := by
  rintro (a | ⟨⟨⟩, ⟨⟩⟩ | ⟨a, a'⟩) (b | ⟨⟨⟩, ⟨⟩⟩ | ⟨b, b'⟩) h <;> simp only [hS] at h
  · rw [hh_inj h]
  all_goals simp_all [hh]
theorem validB : Valid VB.len VB.ch := (valid_ext v0 [fB]).mpr (by decide +kernel)
theorem trB : Tr VB.ch := ⟨by decide, by decide⟩
theorem tieB : Tie fB qB := ⟨fun _ _ => rfl, fun hp => absurd hp (by decide), rfl⟩
def l0 : Fin (2 ^ 256) := ⟨0, by positivity⟩
variable (w : P.Wit)
noncomputable def sys : Sys where
  Ty := Unit
  Stmt := P.Stmt
  Port := P.Ports
  Msg := Unit
  Sym := Unit
  Chal := Bool
  Wit := Unit
  Nonce := Unit
  Salt := Unit
  Str := P.Cl ⊕ (Unit × Unit) ⊕ (Tm × Tm)
  Hash := Tm
  Dig := Tau P.Ports Tm Unit Unit
  Link := Fin (2 ^ 256)
  neLink := ⟨l0⟩
  iop _ := TapeTheorems.Toy.triv fun X _ => Rel X.1 X.2 w ∧ w.Rng X.1.f
  h := hS
  leaf := .inr ∘ .inl
  leaf_inj := Sum.inr_injective.comp Sum.inl_injective
  node := .inr ∘ .inr
  node_inj := Sum.inr_injective.comp Sum.inr_injective
  depth _ := 0
  D _ _ τ := τ
  b _ _ := 0
  K _ _ := 1
  lab _ := none
noncomputable def prf (a : (sys w).Ans) : (sys w).Proof :=
  ⟨(), stmt VB.ch fB, fun _ => .first qB (z 1) (), fun _ => a.2, fun _ => a.1, qB, z 1, fun _ => (), fun _ => (),
    fun _ => ⟨(), (), []⟩, none⟩
noncomputable def tree : Tree (sys w).Query (sys w).Ans := .sample ((prf w (l0, true)).q 0) .leaf fun _ => .leaf
noncomputable def play : Play (sys w) P (tree w) where
  Str := (sys w).Str
  h := hS
  enc := .inl
  G := G
  enc_inj _ _ _ _ := Sum.inl.inj
  h_eq _ _ := rfl
  emb := id
  emb_ok _ h := h
  stm := id
  port := id
  wit _ := w
  nolab _ := rfl
  fresh := by rintro (_ | ⟨a, _⟩); exacts [List.nodup_nil, List.nodup_singleton _]
  Acc H := match H with | .inl _ => False | .inr ⟨a, _⟩ => a.2 = true
  Reader _ := True
  Clash _ := False
  view _ := VB
  claims _ := [o5]
  claims_named _ := List.Subset.refl _
  Rev _ _ := False
  job _ := JB
  proofs H := match H with | .inl _ => [] | .inr ⟨a, _⟩ => [prf w a]
  rows _ _ _ _ _ _ h := h
  native _ _ := validB
  tr _ _ := trB
  approved _ _ h := nomatch h
  ranged _ _ := ⟨fun _ h => List.mem_singleton.mp h ▸ (by decide : 2 ≤ 2 ^ 8), fun _ h => (nomatch h),
    fun _ h => List.mem_singleton.mp h ▸ ⟨by decide, by decide, by decide⟩⟩
  read := by
    rintro (_ | ⟨a, _⟩) h _
    · exact h.elim
    · refine .cons ⟨rfl, rfl, List.Subset.refl _, rfl, ⟨fun i hi => ?_, fun _ _ => ⟨rfl, rfl⟩, Or.inl h⟩,
        tieB⟩ .nil
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl

theorem noShortCol (H) : ¬ (play w).ShortCol H := by
  rintro ⟨x, hx, h⟩
  obtain ⟨a, b⟩ := List.mem_product.mp (List.mem_of_find?_eq_some (a := (x.1, x.2)) hx)
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp a
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp b
  have := s1 (C := VB.short ++ JB.short VB) (by decide +kernel) a (G.mem_only.mp ha).1 b (G.mem_only.mp hb).1 (by have := h.2; rw [← ea, ← eb] at this; exact this)
  exact h.1 (by rw [← ea, ← eb, this])
theorem supB : Sup VB.ch [o5] :=
  ⟨by simp, fun o ho => List.mem_singleton.mp ho ▸ ⟨⟨by decide, by decide, by decide⟩, 0, by decide +kernel, fun f _ hf =>
    (by decide +kernel : ∀ f < 4, o5.nf f ∉ F VB.ch f) f hf⟩, by decide⟩

theorem hyp (W : ℝ) (hW : 0 < W) : (play w).Premises 1 0 4 W (1 / 2 + 12 / W) W fun _ _ => W where
  queries := by rintro (_ | ⟨a, _⟩) <;> simp [tree, Tree.nq]
  QT := by norm_num
  T4 := le_rfl
  links := Fintype.card_fin _
  nolist _ _ := rfl
  reader := (Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le
  clash := (Law.P_false _).le.trans (by positivity)
  short := ((Law.P_mono _ fun H h => noShortCol w H h).trans (Law.P_false _).le).trans (by positivity)
  W0 _ _ := hW
  Wc0 := hW
  digest id i hi := (TapeTheorems.Toy.never _ (by
    rintro H tp ⟨π, hπ, -, U, hU⟩
    rcases (play w).game.line.fail_solves hπ hi hU with ⟨h1, d, h2⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
    · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp h1
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact ne ((h2 u hu).trans (h2 v hv).symm)
    · exact h.1 (hS_inj h.2))).trans (by positivity)
  wide := (TapeTheorems.Toy.never _ fun _ _ ⟨_, _, h⟩ => h.1 (hS_inj h.2)).trans (by positivity)
  m0 := by positivity
  max id i hi := by
    have := one_div_pos.mpr hW
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp only [sys, TapeTheorems.Toy.triv]; norm_num; simp only [div_eq_mul_inv, one_mul] at this ⊢; linarith
theorem toyB (W : ℝ) (hW : 0 < W) : (play w).Premises 1 0 4 W (1 / 2 + 12 / W) W (fun _ _ => W) ∧
    (play w).game.line.law.P (fun H => (play w).Acc H ∧ (play w).Three H) = 1 / 2 ∧
    Play.epsC (sys w) 1 0 4 W (1 / 2 + 12 / W) (fun _ _ => W) + 4 / W = 1 / 2 + 36 / 2 ^ 256 + 28 / W := by
  refine ⟨hyp w W hW, ?_, ?_⟩
  · have t : ∀ H, (play w).Three H := fun _ => Or.inl supB
    refine (congrArg (play w).game.line.law.P (funext fun H => propext (and_iff_left (t H)))).trans ?_
    refine (Tree.E_sample (sys w).oracle _).trans ?_
    have g0 : (sys w).oracle.γ ((prf w (l0, true)).q 0) = 1 := pow_zero _
    simp only [play, Law.E_const, g0, sub_self, zero_mul, zero_add, one_mul]
    refine (Law.E_prod (Law.uniform (sys w).Link) (Law.uniform Bool) fun a => ind (a.2 = true)).trans
      ((Law.E_const (Law.uniform (sys w).Link) ((Law.uniform Bool).E fun b => ind (b = true))).trans ?_)
    simp [Law.E, Law.uniform, ind]
  · have k : (sys w).sumKinds (fun _ _ => 4 / W) = ∑ _ : Unit, ∑ _ ∈ Finset.range 1, 4 / W := rfl
    rw [Play.epsC, k]; simp; ring
end FlatLedger.Toy
