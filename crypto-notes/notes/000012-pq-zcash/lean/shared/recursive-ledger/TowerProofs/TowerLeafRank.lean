import TowerProofs.NlSafe
import TowerProofs.NlRingSwitch
import TowerProofs.NlTopWeight
import TowerProofs.NlGadgetCheck
import TowerProofs.NlZetaCheck
import TowerProofs.NlGlueRows
import TowerProofs.NlSealedDecoders
import TowerProofs.PlainOracleStep
import TowerProofs.NativeLedger
/-! The short tower, rank 0: the leaf. Acceptance is read on the rows of the leaf's verifier program KP; Keccak-f is the only oracle. -/
open Classical
namespace TowerProofs.SliceQuantum
open ReferenceVerifier NL GeneratorTree Leaf
/-- KP = the verifier program, nl = shape and expanded circuit; the rest is fixed by them or is advice -/
structure Lf where
  cid : Rows.D
  (hh nb hd : ℕ)
  KP : KeccakPrograms.Prog
  kv : List KeccakPrograms.HI
  nl : ReferenceVerifier.NL
  M : ℕ → ℕ → ℕ
  (pm inst : ℕ → ℕ)
  (zb cap : ℕ)
namespace Lf
variable (l : Lf)
abbrev κ : FamilyFormats.Par := ⟨false, 63, {l.cid}, l.hd⟩
def ncap : ℕ := l.nl.nblk l.nl.nc
@[reducible] def N : FamilyFormats.KFm l.κ := ⟨Unit, fun _ => l.cid, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self _, fun _ => l.ncap, fun _ i => i, fun _ _ => l.hh + 1, fun _ _ => l.nb⟩
/-- place of the constant 1, and the glue rows of the cell circuit -/
def o : ℕ := 256 * l.pm 0 + 168
/-- instances of glue that are read (the loader's limit) -/
abbrev gn : ℕ := 8192
def g : TowerField.Glue := CellTableRel.glue gn (l.nl.G l.pm)
/-- The leaf check: the lanes ln meet all rows of KP on the item y, and the calls that they hold are in B -/
def Row (B : KeccakPerm.S × KeccakPerm.S → Prop) (y : Dg) (ln : ℕ → TowerField.K) : Prop := (∃ val, l.KP.Sat ln (y.l.getD · 0) val) ∧ ∀ c < l.KP.ncall, B (KeccakPrograms.gate ln c)
/-- the cell circuit holds on w with real BLAKE3 compressions, and its public words are y and the id -/
def Cell (y : Dg) (w : ℕ → TowerField.K) : Prop := Sat RealLg l.o l.zb l.cap l.g w ∧ d4 w (l.o + 1) = y ∧ w (l.o + 5) = .ofNat 64 l.nl.id
structure Ok : Prop where
  lay : 0 < l.ncap ∧ KeccakPrograms.okK l.KP.VT false 20 l.ncap l.hh l.nb 63 l.hd l.kv 0 0 0 false = true
  agr : ∃ VT vid ptr, agreeK l.KP.VT VT vid ptr l.kv l.nl.evs (2 * l.nl.t) l.nl.cks = true
  txt : ∃ (σ : Type) (A : SlotProgramsModel.Adv σ) (s : σ), KeccakPrograms.checkLanes l.KP A s (KeccakPrograms.start false 20 (l.cid.l.map KeccakPrograms.e) l.kv) l.nl.xq = true ∧ 4 + l.nl.xq ≤ KeccakPrograms.hl l.kv 0
  sh : l.nl.Sh
  ok : GeneratorTree.Ok (l.nl.evs.drop (l.ncap + 1)) (4 + l.nl.CK + l.nl.xq) = true
  dag : l.nl.dagOk l.M = true ∧ (∀ j < 78, ∀ b < 64, unitW (l.nl.amA l.M) j b = true) ∧ ∀ q < 4096, l.nl.unitU (l.nl.amA l.M) q = true
  glue : l.nl.GOk ∧ ∀ q ∈ l.nl.rows, ∀ x ∈ q.e, x.2.1 < 44 + l.nl.nwd
  ci : CiOK l.nl
  num : (∀ b < 2 ^ l.nl.NI, l.inst (l.pm b) = b) ∧ ∀ b < l.cap, l.inst b < 2 ^ l.nl.NI
  pub : ∀ (i k : ℕ), l.KP.w[i]? = some (.pub k) → k < 4
noncomputable def tree : TK l.κ := treeK l.ncap l.nl.evs (2 * l.nl.t) l.nl.cks
variable {l} (h : l.Ok)
/-- the extractor: it decodes the table; it reads neither the cell's rows nor a hash -/
noncomputable def ex : List (Tab (List TowerField.K)) → List Q × List Q → ℕ → TowerField.K := @exW l.κ l.nl l.pm l.inst (dUK h.sh.cb) (d0K h.sh.cb) h.sh
def Φ (T : List (Tab (List TowerField.K))) (a : List Q × List Q) : Prop := ∀ y : Dg, a.1 = y.l.map KeccakPrograms.e → l.Cell y (ex h T a)
/-- instances with no entry give rows 0 = 0 -/
theorem glue_ext {n G w} (z : ∀ k s I, n ≤ I → G k s I = []) (s : (CellTableRel.glue n G).Sat w) (m) : (CellTableRel.glue m G).Sat w := by
  simp only [TowerField.Glue.Sat, CellTableRel.glue, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range] at s ⊢
  have k : ∀ {p : ℕ → Prop}, (∀ I < n, p I) → (∀ I, n ≤ I → p I) → ∀ I < m, p I := fun a b I _ => (Nat.lt_or_ge I n).elim (a I) (b I)
  refine ⟨k s.1 fun I l _ _ => ?_, k s.2.1 fun I l _ _ => ?_, k s.2.2 fun I l j _ => ?_⟩ <;> simp only [z _ _ I l]
  exacts [(by decide +kernel : TowerField.fmul .zero .zero = .zero), rfl, by
    induction CellTableRel.grp j with
    | nil => rfl
    | cons _ _ ih => exact (congrArg _ ih).trans (by rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl, List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; exact (by decide +kernel : TowerField.fadd (TowerField.fmul .zero .zero) .zero = .zero))]
/-- with further public words -/
def Φ8 (T : List (Tab (List TowerField.K))) (a : List Q × List Q) : Prop := Φ h T a ∧ 4 + l.nl.xq ≤ a.2.length ∧ ∀ i < 8, i < l.nl.xq → KeccakPrograms.e (ex h T a (l.o + (8 + i))) = a.2.getD (4 + i) 0
theorem safeSliceX : l.tree.Safe (1 / 2 ^ (132 + l.nl.mx)) (Φ8 h) [] := by
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := h.glue; have i0 := h.num.1 0 (Nat.two_pow_pos _)
  have gc := G_col (pm := l.pm) fun q a x b => ⟨((g3 q a).2.2.2.2 x b).2.1, g4 q a x b, ((g3 q a).2.2.2.2 x b).2.2.1⟩; have nw := h.sh.num.2.1
  refine IOP.Safe.mono le_rfl (fun T a _ z => ⟨fun y e => ⟨⟨z.1.1, z.1.2.1, glue_ext (fun k s I u => List.flatMap_eq_nil_iff.2 fun q a => if_neg fun c => ?_) z.1.2.2 _⟩, ?_, z.2.2.1⟩, z.2.2.2⟩) (safeK (zb := l.zb) h.sh (fun ρ K => have hd := Cx.hd_of h.dag.1 h.dag.2.1 h.dag.2.2
    ⟨hd, ⟨h0a _ _ _ _ _, h0b h.sh hd (Cx.hG _ h.glue.1 h.num.1) gc (G_44 fun q a => (g3 q a).2.1) i0⟩, h1 l.κ h.sh ρ, h2 h.sh _ _ ρ, h3 h.sh h.ci _ _ _ ρ K⟩) (show 25 ≤ 63 by omega) h.ok (fun c u => ?_) le_rfl h.num.2 fun I sl l => ?_)
  · have v := (g3 q a).2.2.2.1; have c := c.2.2
    split at c; swap; omega
    rw [← Nat.add_sub_cancel' g1, pow_add] at u v
    exact (c ▸ Nat.div_lt_of_lt_mul v).not_ge ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rwa [Nat.mul_comm]))
  · have := congrArg (List.map KeccakPrograms.lo) (z.2.1.trans e)
    simp only [List.map_map, Function.comp_def, KeccakPrograms.lo_e, List.map_id'] at this
    exact SealedCell.l_inj1 this
  · obtain ⟨j, sl, I, m'⟩ | u := u
    · obtain ⟨x, m, rfl⟩ := List.mem_map.1 m'
      refine ⟨?_, (gc _ _ _ x m).2.trans_le (by omega)⟩
      obtain ⟨q, a, b⟩ := List.mem_flatMap.1 m
      obtain ⟨y, c, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 b).2
      have := g4 q a y c; have v := ((g3 q a).2.2.2.2 y c).1
      have w : (if y.2.2.1 = 1 then y.1 / 2 ^ l.nl.kb * 2 ^ l.nl.kb + I % 2 ^ l.nl.kb else y.1) < 2 ^ l.nl.NI := by
        split; swap; exact v
        rw [← Nat.add_sub_cancel' g1, pow_add] at v ⊢
        have := Nat.mul_le_mul_left (2 ^ l.nl.kb) (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul v)); have := Nat.mod_lt I (Nat.two_pow_pos l.nl.kb); rw [Nat.mul_succ] at *; rw [Nat.mul_comm]; omega
      dsimp only; rw [show ∀ z, (256 * z + 122 + y.2.1) / 256 = z from fun z => by omega, h.num.1 _ w]; exact w
    · rw [show c / 256 = l.pm 0 by omega, i0]; exact ⟨Nat.two_pow_pos _, by omega⟩
  · exact List.flatMap_eq_nil_iff.2 fun q a => if_neg fun c => by have := (g3 q a).2.2.1; omega
/-- The leaf at its own margin -/
theorem safeX : l.tree.Safe (1 / 2 ^ (132 + l.nl.mx)) (Φ h) [] := IOP.Safe.mono le_rfl (fun _ _ _ z => z.1) (safeSliceX h)
theorem safe8 : l.tree.Safe (1 / 2 ^ 132) (Φ8 h) [] := IOP.Safe.mono (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) (fun _ _ _ z => z) (safeSliceX h)
theorem safe : l.tree.Safe (1 / 2 ^ 132) (Φ h) [] := IOP.Safe.mono le_rfl (fun _ _ _ z => z.1) (safe8 h)
include h in
theorem Row.ex8 {B y ln} (r : l.Row B y ln) : ∃ b, FamilyFormats.Ex B l.N () l.tree (some l.cid) [] [] (y.l.map KeccakPrograms.e, b) ∧ ∀ i < l.nl.xq, 4 + i < b.length → b.getD (4 + i) 0 = KeccakPrograms.e (ln (16 + 2 * i)) := by
  obtain ⟨⟨val, s⟩, c⟩ := r; obtain ⟨_, _, _, t⟩ := h.txt; obtain ⟨_, _, _, a⟩ := h.agr
  obtain ⟨_, x, z⟩ := KeccakPrograms.leaf_ex8 (N := l.N) (f := ()) (fun _ => ⟨rfl, rfl, rfl⟩) h.lay.1 t.1 h.lay.2 t.2 s c default
  obtain ⟨b, ⟨u, rfl⟩, x⟩ := agreeK_pre a x
  exact ⟨b, x, fun i m n => by rw [List.getD_eq_getElem?_getD, ← List.getElem?_append_left (l₂ := u) n, z i m]; rfl⟩
include h in
theorem Row.ex {B y ln} (r : l.Row B y ln) : ∃ b, FamilyFormats.Ex B l.N () l.tree (some l.cid) [] [] (y.l.map KeccakPrograms.e, b) := (r.ex8 h).imp fun _ x => x.1
abbrev Lg (l : Lf) := Finset (FamilyFormats.St × FamilyFormats.Cell l.κ)
/-- w is decoded from a transcript that the log D accepts -/
def Dec (D : l.Lg) (w : ℕ → TowerField.K) : Prop := ∃ tr a, l.N.fmt.Acc (· ∈ D) () (FamilyFormats.up l.tree) [] tr a ∧ w = ex h (l.N.fmt.tabs (· ∈ D) () tr) a
def Know (D : l.Lg) : Prop := ∀ y ln, l.Row (FamilyFormats.prim l.κ (· ∈ D)) y ln → ∃ w, Dec h D w ∧ l.Cell y w
theorem know {D} (k : l.N.Know (fun _ => l.tree) (fun _ => Φ h) D) : Know h D := fun y _ r =>
  have ⟨_, x⟩ := r.ex h; have ⟨tr, a, f⟩ := k () _ x; ⟨_, ⟨tr, _, a, rfl⟩, f y rfl⟩
/-- and the K words of block 0 are the lanes that follow the item in the first call -/
def KnowBlock (D : l.Lg) : Prop := ∀ y ln, l.Row (FamilyFormats.prim l.κ (· ∈ D)) y ln → ∃ w, Dec h D w ∧ l.Cell y w ∧ ∀ i < 8, i < l.nl.xq → w (l.o + (8 + i)) = ln (16 + 2 * i)
theorem knowLeaf {D} (k : l.N.Know (fun _ => l.tree) (fun _ => Φ8 h) D) : KnowBlock h D := fun y _ r =>
  have ⟨_, x, z⟩ := r.ex8 h; have ⟨tr, a, f⟩ := k () _ x; ⟨_, ⟨tr, _, a, rfl⟩, f.1 y rfl, fun i u v => by simpa only [KeccakPrograms.lo_e] using congrArg KeccakPrograms.lo ((f.2.2 i u v).trans (z i v ((Nat.add_lt_add_left v 4).trans_le f.2.1)))⟩
theorem hK : l.κ.J + 1 ≤ 2 ^ 16 := show 63 + 1 ≤ _ by norm_num
@[reducible] noncomputable def I (l : Lf) := FamilyFormats.ideal l.κ hK
variable {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell l.κ) β) (hQ : ∀ ω, (A.calls (l.I.ans ω)).length ≤ Q)
include q0 hQ
/-- Keccak-f ideal, at most Q ≤ 2^129 queries: the chance that some leaf passing on logged calls does not decode to a witness of the cell circuit over real BLAKE3 is at most BlakeCipher.NF.b1 (1/2^132) 1 Q. -/
theorem step0 : l.I.Pr (fun ω => ¬ Know h (l.I.log ω A ∅)) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) 1 Q :=
  (l.I.Pr_mono fun _ => mt (know h)).trans (FamilyFormats.KFm.knowK (fun _ => safe h) (by rw [Finset.card_singleton]; norm_num) hK q0 A hQ)
omit q0 hQ in
theorem list {D} (k : Know h D) : ∀ L : List (Dg × (ℕ → TowerField.K)), ∃ W : List (ℕ → TowerField.K), W.length ≤ L.length ∧ (∀ w ∈ W, Dec h D w) ∧ ∀ x ∈ L, l.Row (FamilyFormats.prim l.κ (· ∈ D)) x.1 x.2 → ∃ w ∈ W, l.Cell x.1 w
  | [] => ⟨[], le_rfl, nofun, nofun⟩
  | x :: L => by
    obtain ⟨W, a, b, c⟩ := list k L
    by_cases r : l.Row (FamilyFormats.prim l.κ (· ∈ D)) x.1 x.2
    · obtain ⟨w, u, v⟩ := k _ _ r
      exact ⟨w :: W, Nat.succ_le_succ a, List.forall_mem_cons.2 ⟨u, b⟩, List.forall_mem_cons.2 ⟨fun _ => ⟨w, .head _, v⟩, fun y m t => (c y m t).imp fun _ z => ⟨.tail _ z.1, z.2⟩⟩⟩
    · exact ⟨W, a.trans (Nat.le_succ _), b, List.forall_mem_cons.2 ⟨fun t => (r t).elim, c⟩⟩
end Lf
/-- the cell: keys and constants C, signature rows Γ, r signer rows, header of items -/
structure Ce where
  C : Cell.Par
  Γ : Gd
  r : ℕ
  hd : List TowerField.K
def Ce.Ok (c : Ce) (l : Lf) : Prop := (∃ cols find lg jm a, check ⟨l.o, l.zb, l.cap, tableK l.g, cols, find, c.C, Cell.kd c.C, c.Γ⟩ c.r lg jm = .ok a) ∧ c.r ≤ 16 ∧ c.hd.length = 6
/-- L0: the native rules over real keyed BLAKE3 (strings S), each item with a leaf of the list L that passes on the Keccak calls B -/
def L0 (l : Lf) (c : Ce) (P : SealedCell.Par) (B : KeccakPerm.S × KeccakPerm.S → Prop) (L : List (Dg × (ℕ → TowerField.K))) (S : SealedCell.Qy → Prop) (s : SealedCell.Led) : Prop :=
  SealedCell.Led0 (SealedCell.real c.C fun _ _ _ => False) P c.hd S (fun y => ∃ ln, (y, ln) ∈ L ∧ l.Row B y ln) s
/-- at most one decoded witness a leaf; they give the premises of the ledger theorems, or a collision of the real hash among S and the strings that they hold -/
def GoodProof {l : Lf} (h : l.Ok) (c : Ce) (D : l.Lg) : Prop := ∀ P L S s, L0 l c P (FamilyFormats.prim l.κ (· ∈ D)) L S s →
  ∃ W : List (ℕ → TowerField.K), W.length ≤ L.length ∧ (∀ w ∈ W, Lf.Dec h D w) ∧ (WitW c.C c.Γ l.zb l.cap W S P c.r s ∨ Brk c.C (QW c.C l.zb l.cap W S))
theorem good0 {l : Lf} {h : l.Ok} {c : Ce} (k : c.Ok l) {D} (n : Lf.Know h D) : GoodProof h c D := fun _ L _ _ a =>
  have ⟨W, u, v, x⟩ := Lf.list h n L; have ⟨⟨_, _, _, _, _, e⟩, r, t⟩ := k
  ⟨W, u, v, led_wit e r t (fun _ ⟨_, m, z⟩ => (x _ m z).imp fun _ y => ⟨y.1, y.2.1, y.2.2.1⟩) a⟩
theorem leaf_fail_bound {l : Lf} (h : l.Ok) {c : Ce} (k : c.Ok l) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell l.κ) β) (hQ : ∀ ω, (A.calls (l.I.ans ω)).length ≤ Q) :
    l.I.Pr (fun ω => ¬ GoodProof h c (l.I.log ω A ∅)) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) 1 Q := (l.I.Pr_mono fun _ => mt (good0 k)).trans (Lf.step0 h q0 A hQ)
#print axioms leaf_fail_bound
end TowerProofs.SliceQuantum
