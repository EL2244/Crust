import TowerBytes.ListProofImage
import TowerProofs.FormatKinds
import TowerProofs.MaskedTopLemmas
import TowerProofs.RegistryKeccak
import TowerZeroKnowledge.BuiltNodeHiding
/-! Tests on the files of the one-proof prototype that imply the hypotheses of safeQ, safeMX and hides, and the round errors of a batch. -/
namespace OneProof
open TowerProofs ByteImages SlotProgramsModel ReferenceVerifier SliceQuantum
open Rgs (dK0)

/-- A step: its record r (numbers and levels), its program file b, and a certificate for each level. -/
structure Step where
  (r b : ByteArray)
  lv : List LvC

namespace Step
variable (s : Step) (P : Prog)
def raw : ReferenceVerifier.Fmt := let f := ListProofImage.fmtN s.r s.b; { f with nU := f.nU + r32 s.r 16 }
def fmt : ReferenceVerifier.Fmt := TL.nP P s.raw
def none : LvC := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def first : LvC := s.lv.headD none
/-- the digest by which the registry names the format -/
def digest (net branch : TowerField.K) : Rows.D :=
  hashW (ws "pq/proof/node/fmt".toUTF8 0 4 ++ [net, branch] ++ ws s.r 72 40 ++ ws s.r 0 8 ++ (ByteImages.hash s.b).l ++ List.replicate 8 0 ++ ListProofImage.NDG)
def program : List Bool := let f := s.fmt P; decide (f.X = 4 ∧ 11 ≤ f.tab) :: sides f P
def levels : Bool := TL.lvB (s.fmt P) (.inl s.first, s.lv.tail)

/-- true values for all tables, given the programs T of the other formats -/
noncomputable def tables (T : ℕ → Prog) (t : ℕ) (v : List (List Q)) : Q := let y := WeightExact.vx v
  if t < 11 then tabN t y else let U := if t = (s.fmt P).tab then P else T t; tabP U y (inner U.view y)
variable {s P}
theorem tabs (h : 11 ≤ (s.fmt P).tab) (T) : ∃ TB, Tabs (s.fmt P) P TB (s.tables P T) :=
  tabs_ex (fun t y => if t < 11 then tabN t y else let U := if t = (s.fmt P).tab then P else T t; tabP U y (inner U.view y))
    (fun t => by split; exacts [ProgramTables.tabN_ml ‹_›, ProgramTables.tabP_ml _ _]) (fun _ l => funext fun _ => if_pos l)
    (funext fun _ => by rw [if_neg (by omega), if_pos rfl])

/-- An unmasked step that passes meets the hypotheses of safeQ at four extra bits. -/
theorem plain (a : (s.program P).all id = true) (b : s.levels P = true) (T) : let f := s.fmt P
    f.X = 4 ∧ ∃ TB, Tabs f P TB (s.tables P T) ∧ Good f P TB (TL.q0 f) f.lv.tail (.inl s.first) s.lv.tail := by
  simp only [program, List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨TB, t⟩ := tabs a.1.2 T
  exact ⟨a.1.1, TB, t, good_of_sides TB a.2 rfl rfl (TL.lv_of b) ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩
end Step

/-- Advice for the masked step: places of pads and products, re-pads, constraints of products, free words. -/
structure Masks where
  lw : ℕ → ℕ
  lp : ℕ → ℕ → ℕ
  ui : List ℕ → ℕ
  rl : List (ℕ × ℕ × ℕ)
  row : ℕ → ℕ → ℕ
  z : (ℕ → Bool) × (ℕ → ℕ) × (ℕ → Option (ℕ × ℕ))
def Masks.pads (m : Masks) : Pads := ⟨m.lw, m.lp, m.ui, lg (m.rl.length + 12), m.rl⟩

namespace Step
variable (s : Step) (P : Prog) (m : Masks)
/-- the first slot of the pads, and the slot of the free product -/
def po : ℕ := r32 s.b 180
def s0 : ℕ := r32 s.b 188
def q1 : Lv := (s.fmt P).lv.tail.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
def second : LvC := s.lv.tail.headD none
def levelsM : Bool := let f := s.fmt P
  decide (f.lv.length = s.lv.length ∧ BotM f (TL.q0 f) (s.q1 P) (f.lv.drop 2) s.first s.second (s.lv.drop 2) ∧ (TL.q0 f).lk + lg (TL.q0 f).nco ≤ 32)
def masks : List Bool := MaskedSides.sides (s.fmt P) P s.po m.lw m.lp m.ui m.rl m.row
def hidden : List Bool := hzB (s.fmt P) P m.pads s.first.k s.s0 s.po m.z m.row
variable {s P m}
attribute [local irreducible] sides MaskedSides.sides BotM PadCensus.cenB in
/-- The masked step that passes meets the hypotheses of safeMX at four extra bits, and hides. -/
theorem masked (a : (s.program P).all id = true) (b : s.levelsM P = true) (c : (s.masks P m).all id = true) (d : (s.hidden P m).all id = true) (T) :
    let f := s.fmt P
    f.X = 4 ∧ ∃ TB, Tabs f P TB (s.tables P T) ∧ GoodM f P TB m.pads (TL.q0 f) (s.q1 P) (f.lv.drop 2) s.first s.second (s.lv.drop 2) ∧ GoodX f P ∧
      ∀ ky, Hides (coin0 1024) dK0 (unK dK0 ky) fl (fun y => WeightExact.pubV f (words dK0 f y)) f P TB m.pads (TL.q0 f) s.first m.z.1 s.s0 := by
  simp only [program, List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq] at a
  simp only [levelsM, decide_eq_true_eq] at b
  simp only [hidden, hzB, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_true] at d
  obtain ⟨TB, t⟩ := tabs a.1.2 T
  have g := goodV TB a.2 rfl rfl rfl b.2.1 c
  exact ⟨a.1.1, TB, t, g.1, g.2.1, fun ky => hides _ _ _ g.1 (by show 4096 ≤ 1 + 4 * 1024; omega)
    (fun w => by have := toQ_fl w []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [toQ])
    b.2.2 d.1 d.2.1 (fun y k => leaf_of (d.2.2.1 y k)) d.2.2.2.1 d.2.2.2.2⟩
end Step

/-- A batch format: its record r, the wallet verifier's program, the schedule of its sums, and certificates. -/
structure Batch where
  (r prog sched : ByteArray)
  lv : List LvC
namespace Batch
variable (t : Batch)
def vk : Vk := vk0 (KeccakPrograms.ByteWires.parse t.prog) t.sched (TL.nF (fmtK t.r))
/-- the last two tests: the slots hold all calls of the wallet verifier, and its public words are those of an item -/
def ok (k : Vk) : Bool := TL.gU k (.inl (t.lv.headD Step.none), t.lv.tail) && decide (k.f.X = 4 ∧ k.f.ns = 2 ^ (k.f.gg + 4)) &&
  decide (k.P.ncall ≤ 64 * k.f.neu) && k.P.w.all fun | .pub j => decide (j < 4) | _ => true
/-- A batch format that passes meets the hypothesis of clK_ok at four extra bits. -/
theorem good (h : t.ok t.vk = true) : t.vk.f.X = 4 ∧ t.vk.GoodK (TL.q0 t.vk.f) t.vk.f.lv.tail (.inl (t.lv.headD Step.none)) t.lv.tail := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have g := TL.gU_ok rfl h.1.1.1; have n := g.num
  exact ⟨h.1.1.2.1, g.lv, g.con, g.sch, n.1, n.2.1, n.2.2.1, n.2.2.2.1, h.1.1.2.2, n.2.2.2.2.2⟩
/-- The round errors of a batch format that passes: in each slot J, the extracted lanes meet all rows of the wallet verifier's program on item J of the statement, and all its calls are true calls of Keccak-f. -/
theorem safe (h : t.ok t.vk = true) : let k := t.vk; let q := TL.q0 k.f; let p : LvC ⊕ UdC := .inl (t.lv.headD Step.none)
    (k.VK (coin0 1024) dK0 q k.f.lv.tail p t.lv.tail).Safe (1 / 2 ^ 132) (fun T o => ∀ J, 2 * J < k.f.ns →
      let ln := (Rgs.clK 1024 k q k.f.lv.tail p t.lv.tail (fun _ => ()) T o J).ln
      (∃ val, k.P.Sat ln ((Bt.item (words dK0 k.f o.1) J).l.getD · 0) val) ∧ ∀ c < k.P.ncall, Bt.RealK (KeccakPrograms.gate ln c)) [] := by
  intro k q p
  obtain ⟨x, g⟩ := t.good h; have e := g.num.2.2.2.2.1
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at h
  refine IOP.Safe.mono (by rw [x]) (fun T a _ y J m => ?_) (Rgs.clK_ok g le_rfl fun _ => ())
  rw [e, pow_succ] at m
  obtain ⟨⟨s1, s2⟩, u⟩ := y J (by omega)
  refine ⟨⟨_, fun i z v => (s1 i z v).trans ?_, s2⟩, fun c v => u c (v.trans_le h.1.2)⟩
  cases z with
  | pub j =>
    have w : ∀ i < k.f.ns, (words dK0 k.f a.1).getD i 0 = dK0 a.1 i := fun i t => by simp [words, R, t]
    rw [Bt.item, w _ (by rw [e, pow_succ]; omega), w _ (by rw [e, pow_succ]; omega)]
    match j, of_decide_eq_true (h.2 _ (Array.mem_of_getElem? v)) with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ => rfl
end Batch
#print axioms Step.plain
#print axioms Step.masked
#print axioms Batch.safe
end OneProof
