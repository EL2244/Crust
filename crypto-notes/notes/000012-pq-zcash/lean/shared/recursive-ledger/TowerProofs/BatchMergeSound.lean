import TowerProofs.UnionLaneProgram
import TowerProofs.BatchMergeDefs
import LedgerRules.ProofTowerChain
/-! What the rows of the batch program and the merge program say: the children are accepted, and the glue of the chain holds on the client's calls. -/
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.BlakeCipher Rows IndexMaps LedgerRules.Chain
def LF0 : TowerField.K := 0x40#64
/-- a middle block of BLAKE3 -/
def Hs0 (B : In × Out → Prop) (h D A y : Q × Q) : Prop := ∃ o, B (mkIn 0 LF0 [h.1, h.2, D.1, D.2, A.1, A.2], o) ∧ dq (out4 (mkIn 0 LF0 [h.1, h.2, D.1, D.2, A.1, A.2]) o) = d2 y.1 y.2
/-- a lift row: opening of the upper anchor, path lowest level first (true = right child) -/
structure Lw where
  e : Q
  (rt hr sp : Q × Q)
  path : List (Bool × Q × Q)
def Clm (B : In × Out → Prop) (h : Q × Q) : List (Bool × Q × Q) → Q × Q → Q × Q → Prop
  | [], a, r => a = r
  | x :: l, a, r => ∃ y, (if x.1 then Hsh B h x.2 a y else Hsh B h a x.2 y) ∧ Clm B h l y r
def Opn (B : In × Out → Prop) (h : Q × Q) (e : Q) (rt hr sp an : Q × Q) : Prop := BitVec.toNat e < 2 ^ 64 ∧ ∃ m, Hs0 B h (e, 0) rt m ∧ Hsh B m hr sp an
def Lw.Ok (B : In × Out → Prop) (u : UK) (l : Lw) (a an : Q × Q) : Prop := Opn B u.hA l.e l.rt l.hr l.sp an ∧ l.path.length = u.spd ∧ Clm B u.hS l.path a l.sp
def UpB (B : In × Out → Prop) (u : UK) (a an : Q × Q) : Prop := ∃ l : Lw, l.Ok B u a an
/-- (itemV, itemS) of the slots of a union batch -/
def cellsU (S : List Q) : List ((Q × Q) × Q × Q) := (List.range (S.length / 4)).map fun i => (pr S (2 * i), pr S (2 * i + 1))
theorem Hsh.mono {B C : In × Out → Prop} (k : ∀ g, B g → C g) {h} (a b y) : Hsh B h a b y → Hsh C h a b y := fun ⟨o, x, e⟩ => ⟨o, k _ x, e⟩
theorem Clm.mono {B C : In × Out → Prop} (k : ∀ g, B g → C g) {h} : ∀ l a r, Clm B h l a r → Clm C h l a r
  | [], _, _, e => e
  | x :: l, _, _, ⟨y, e, c⟩ => ⟨y, by split at e <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> exact e.mono k .., Clm.mono k l _ _ c⟩
theorem UpB.mono {B C : In × Out → Prop} (k : ∀ g, B g → C g) {u} (a b) : UpB B u a b → UpB C u a b :=
  fun ⟨l, ⟨e, m, ⟨o, x, y⟩, z⟩, n, c⟩ => ⟨l, ⟨e, m, ⟨o, k _ x, y⟩, z.mono k ..⟩, n, c.mono k ..⟩
namespace ChainGlue
section sim
variable {V W : Type} [Cst V] [Cst W] {f : V → W} (hf : ∀ c, f (cst c) = cst c) (u : UK)
abbrev m (f : V → W) (a : V × V) : W × W := (f a.1, f a.2)
include hf
theorem c2_map (q) : m f (c2 q) = c2 q := by simp only [m, c2, hf]
theorem p2_map (o : List V) : p2 (o.map f) = m f (p2 o) := by simp only [m, p2, ← List.map_tail, h0_map hf]
theorem in2_sim {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : Sim f (in2 k) (in2 k') := .op' rfl fun a => .op' rfl fun b => by rw [h0_map hf, h0_map hf]; exact h (_, _)
theorem fresh_sim (c z) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (fresh c z k) (fresh c (f z) k') := by
  cases c; exacts [h _, .op' rfl fun o => h0_map hf o ▸ h _]
theorem hsh_sim (l x a b) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : Sim f (hsh l x a b k) (hsh l (m f x) (m f a) (m f b) k') := .op' rfl fun o => p2_map hf o ▸ h _
theorem hsc_sim (l q a b) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : Sim f (hsh l (c2 q) a b k) (hsh l (c2 q) (m f a) (m f b) k') := by have := hsh_sim hf l (c2 q) a b h; rwa [c2_map hf] at this
theorem hit_sim (a b) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : Sim f (hit u a b k) (hit u (m f a) (m f b) k') := hsc_sim hf _ _ _ _ h
theorem nul_sim (t a b c) {k k'} (h : Sim f k k') : Sim f (nul t a b c k) (nul (f t) (f a) (f b) c k') := sum2_sim hf _ _ _ fun x => .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf]) fun _ => h
theorem nu1_sim (t a) {k k'} (h : Sim f k k') : Sim f (nul t a (cst 0) 1 k) (nul (f t) (f a) (cst 0) 1 k') := by have := nul_sim hf t a (cst 0) 1 h; rwa [hf] at this
theorem tie_sim (t a b) {k k'} (h : Sim f k k') : Sim f (tie t a b k) (tie (f t) (m f a) (m f b) k') := nul_sim hf _ _ _ _ (nul_sim hf _ _ _ _ h)
theorem opn_sim {k k'} (h : ∀ x y, Sim f (k x y) (k' (m f x) (m f y))) : Sim f (opn u k) (opn u k') := in2_sim hf fun _ => in2_sim hf fun _ => hsc_sim hf _ _ _ _ fun _ => .op' rfl fun x =>
  .op' (by simp only [Ins.map, List.map_nil, h0_map hf]) fun _ => .op' rfl fun _ => in2_sim hf fun _ => in2_sim hf fun _ => hsh_sim hf _ _ _ _ fun _ => h _ _
theorem up_sim (w) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : ∀ n i a, Sim f (up u w n i a k) (up u (f w) n i (m f a) k')
  | 0, _, _ => h _
  | n + 1, i, a => bitv_sim hf _ [w] _ fun _ => .op' rfl fun o => by
    rw [← List.map_drop, p2_map hf, p2_map hf]; exact hsc_sim hf _ _ _ _ fun y => up_sim w h n (i + 1) y
theorem near_sim (an sp a w i) {k k'} (h : Sim f k k') : Sim f (near u an sp a w i k) (near u (m f an) (m f sp) (m f a) (f w) i k') := up_sim hf u w (fun _ => bitv_sim hf _ [w] _ fun p =>
  tie_sim hf _ _ _ (by have := sum2_sim hf p (cst 0) 1 (k := fun q => tie q a an k) (k' := fun q => tie q (m f a) (m f an) k') fun _ => tie_sim hf _ _ _ h; rwa [hf] at this)) _ _ _
theorem sel_sim (t a o) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (sel t a o k) (sel (f t) (f a) (f o) k') := sum2_sim hf _ _ _ fun _ => .op' rfl fun y => h0_map hf y ▸ h _
theorem push_sim (t o x) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : Sim f (push u t o x k) (push u (f t) (m f o) (m f x) k') := hit_sim hf u _ _ fun _ => sel_sim hf _ _ _ fun _ => sel_sim hf _ _ _ fun _ => h (_, _)
theorem word_sim (z d s) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : Sim f (word u z d s k) (word u z (m f d) (m f s) k') := by
  cases z; exacts [h _, hsc_sim hf _ _ _ _ h]
theorem slots_sim (z an sp b) {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : ∀ n i w s o, Sim f (slots u z an sp b n i w s o k) (slots u z (m f an) (m f sp) (b.map f) n i (f w) (s.map f) (m f o) k')
  | 0, _, _, _, _ => h _
  | n + 1, i, w, s, o => fresh_sim hf _ _ fun w => bitv_sim hf _ _ _ fun _ => in2_sim hf fun _ => in2_sim hf fun _ => near_sim hf u _ _ _ _ _ <| hsc_sim hf _ _ _ _ fun _ => by
    rw [← List.map_drop, ← List.map_drop, p2_map hf, p2_map hf]
    exact tie_sim hf _ _ _ (word_sim hf u _ _ _ fun _ => push_sim hf u _ _ _ fun o => slots_sim z an sp b h n (i + 1) w _ o)
theorem fin_sim (o an r) : Sim f (fin u o an r) (fin u (m f o) (m f an) (r.map f)) := hit_sim hf u _ _ fun y => out2_sim hf 1 [y.1, y.2] (.ret _)
theorem chd_sim (c fd S) {k k'} (h : Sim f k k') : Sim f (child c (c2 fd) [] S fun _ => k) (child c (c2 fd) [] (S.map f) fun _ => k') := by
  have := child_sim hf c (c2 fd) [] S (k := fun _ => k) (k' := fun _ => k') fun _ => h; rwa [show (f _, f _) = _ from c2_map hf fd] at this
theorem txtB_sim (z c fd) : Sim f (txtB u z c fd) (txtB u z c fd) := inps_sim (fun S => chd_sim hf c fd S <| opn_sim hf u fun an sp => inps_sim (fun b => by
  have := slots_sim hf u z an sp b (k := fun o => fin u o an S) (k' := fun o => fin u o (m f an) (S.map f)) (fun _ => fin_sim hf u _ _ _) (c.ns / if z then 4 else 2) 0 (cst 0) S (c2 (0, 0))
  rwa [hf, c2_map hf] at this) _ []) _ []
theorem sum3_sim (a b c) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (sum3 a b c k) (sum3 (f a) (f b) (f c) k') :=
  .op' rfl fun x => .op' (by simp only [Ins.map, List.map_nil, h0_map hf]) fun y => h0_map hf y ▸ h _
theorem steps_sim {k k'} (h : ∀ x, Sim f (k x) (k' (m f x))) : ∀ n i z g c d o, Sim f (steps u n i z g c d o k) (steps u n i (f z) (f g) (m f c) (m f d) (m f o) k')
  | 0, _, _, _, _, _, _ => h _
  | n + 1, i, _, _, _, _, _ => fresh_sim hf _ _ fun z => bitv_sim hf _ [z] _ fun _ => bitv_sim hf _ [z] _ fun _ => bitv_sim hf _ [z] _ fun _ => sum2_sim hf _ _ _ fun e => in2_sim hf fun p => in2_sim hf fun _ =>
    hsc_sim hf _ _ _ _ fun _ => tie_sim hf _ _ _ <| tie_sim hf _ _ _ <| nu1_sim hf _ _ <| nu1_sim hf _ _ <| sum3_sim hf _ _ _ fun a => sum3_sim hf _ _ _ fun b => push_sim hf u _ _ _ fun o => steps_sim h n (i + 1) z e p (a, b) o
theorem kid_sim (c fd an sp) {k k'} (h : ∀ x y, Sim f (k x y) (k' (m f x) (m f y))) : Sim f (kid u c fd an sp k) (kid u c fd (m f an) (m f sp) k') :=
  in2_sim hf fun _ => in2_sim hf fun _ => .op' rfl fun z => h0_map hf z ▸ near_sim hf u _ _ _ _ _ (hsc_sim hf _ _ _ _ fun y => chd_sim hf c fd [y.1, y.2] (h _ _))
theorem txtM_sim (n c fd) : Sim f (txtM u n c fd) (txtM u n c fd) := opn_sim hf u fun an sp => kid_sim hf u c fd an sp fun x y => kid_sim hf u c fd an sp fun x' y' => by
  have := steps_sim hf u (k := fun o => fin u o an [y.1, y.2, y'.1, y'.2]) (k' := fun o => fin u o (m f an) _) (fun _ => fin_sim hf u _ _ _) n 0 (cst 0) (cst 1) x x' (c2 (0, 0))
  rwa [hf, hf, c2_map hf] at this
end sim
variable {B : In × Out → Prop} {ϖ : Par} {u : UK} {r : List Q}
theorem in2_inv {k p} (h : Rn B ϖ (in2 k) p r) : ∃ x p, Rn B ϖ (k x) p r := have ⟨a, _, h⟩ := inp_inv h; have ⟨b, p, h⟩ := inp_inv h; ⟨(a, b), p, h⟩
theorem fresh_inv {c z k p} (h : Rn B ϖ (fresh c z k) p r) : ∃ x p, Rn B ϖ (k x) p r := by
  cases c; exacts [⟨_, _, h⟩, inp_inv (k := fun o => k (h0 o)) h]
theorem hs2_inv {x a b k p} (h : Rn B ϖ (hsh 0x0a00000040#64 x a b k) p r) : ∃ y, Hsh B x a b y ∧ Rn B ϖ (k y) p r := have ⟨o, m, h⟩ := call_inv h; ⟨_, ⟨o, m, rfl⟩, h⟩
theorem hit_inv {a b k p} (h : Rn B ϖ (hit u a b k) p r) : ∃ y, Hsh B u.hI a b y ∧ Rn B ϖ (k y) p r := hs2_inv h
theorem enfz {ps c k p} (h : Rn B ϖ (.op (.enf ps c) k) p r) : dotV c ps = 0 ∧ Rn B ϖ (k []) p r := by
  simp only [Rn, nat, arith] at h; by_cases q : dotV c ps = 0
  · rw [if_pos q] at h; exact ⟨q, h⟩
  · rw [if_neg q] at h; cases h
theorem nul_inv {t a b c k p} (h : Rn B ϖ (nul t a b c k) p r) : (t = 0 ∨ a + b = c) ∧ Rn B ϖ k p r :=
  have ⟨e, h⟩ := enfz (sum2_inv h); ⟨(mul_eq_zero.1 ((add_zero _).symm.trans e)).imp_right CharTwo.add_eq_zero.1, h⟩
theorem nu1_inv {t a k p} (h : Rn B ϖ (nul t a (cst 0) 1 k) p r) : (t = 0 ∨ a = 1) ∧ Rn B ϖ k p r := (nul_inv h).imp_left (.imp_right (add_zero a).symm.trans)
theorem tie_inv {t a b k p} (h : Rn B ϖ (tie t a b k) p r) : (t = 0 ∨ a = b) ∧ Rn B ϖ k p r :=
  have ⟨x, h⟩ := nul_inv h; have ⟨y, h⟩ := nul_inv h
  ⟨x.elim .inl fun x => y.imp_right fun y => Prod.ext (CharTwo.add_eq_zero.1 x) (CharTwo.add_eq_zero.1 y), h⟩
theorem hi_bit (x : Q) (j) (l : j < 64) : ∀ n, (Q.apl (fun i => if i < 64 then 0 else Q.of (2 ^ (i - 64))) x n).bit j = (decide (j + 64 < n) && x.bit (j + 64))
  | 0 => by simp [Q.apl, Q.bit, show (0 : Q) = 0#128 from rfl]
  | n + 1 => by
    have e : (if n < 64 then 0 else Q.of (2 ^ (n - 64))).bit j = decide (n = j + 64) := by
      split
      · simp [Q.bit, show (0 : Q) = 0#128 from rfl]; omega
      · simp only [Q.bit, Q.of, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; rw [decide_eq_true (by omega), Bool.true_and, decide_eq_decide]; omega
    rw [Q.apl]; split
    · next c => rw [Q.bit_add, hi_bit x j l n, e]; by_cases c' : n = j + 64
                · subst c'; simp [c]
                · simp [c', show j + 64 < n + 1 ↔ j + 64 < n by omega]
    · next c => rw [hi_bit x j l n]; by_cases c' : n = j + 64
                · subst c'; simp [c]
                · simp [show j + 64 < n + 1 ↔ j + 64 < n by omega]
theorem sel_inv {t : Bool} {a o k p} (h : Rn B ϖ (sel (if t then 1 else 0) a o k) p r) : Rn B ϖ (k (if t then a else o)) p r := by
  have h := dot_inv (sum2_inv h)
  rwa [show h0 [dotV o [(if t then 1 else 0, a + o + 0)]] = if t then a else o by cases t <;> simp [h0, dotV, add_assoc, CharTwo.add_self_eq_zero]] at h
theorem push_inv {t : Bool} {o x k p l} (c : Ch (0, 0) (Hsh B u.hI) l o) (h : Rn B ϖ (push u (if t then 1 else 0) o x k) p r) : ∃ y, Ch (0, 0) (Hsh B u.hI) (if t then x :: l else l) y ∧ Rn B ϖ (k y) p r := by
  obtain ⟨y, e, h⟩ := hit_inv h; have h := sel_inv (sel_inv h); cases t; exacts [⟨_, c, h⟩, ⟨_, .cons c e, h⟩]
theorem fin_inv {o an s p} (h : Rn B ϖ (fin u o an s) p r) : r = s ∧ Hsh B u.hI o an (ϖ.x 1, ϖ.x 2) := by
  obtain ⟨y, e, h⟩ := hit_inv h; obtain ⟨q, h⟩ := out2_inv rfl h
  replace h : OP.Runs B (.ret (if p = [] then some s else none)) (some r) := h
  simp only [pb, List.cons.injEq, and_true] at q; rw [← q.1, ← q.2]
  split at h <;> cases h; exact ⟨rfl, e⟩
theorem sum3_inv {a b c k p} (h : Rn B ϖ (sum3 a b c k) p r) : Rn B ϖ (k (a + b + c)) p r := (show 1 * a + (1 * b + (1 * c + 0)) = a + b + c by ring) ▸ h
theorem form_inv {ts c k p} (h : Rn B ϖ (.op (.form ts c) k) p r) : Rn B ϖ (k [formV ϖ.VT c ts]) p r := h
theorem mux_inv {b c d k p} (h : Rn B ϖ (.op (.mux b c d) k) p r) : ∃ x y p, Rn B ϖ (k (if b = 0 then [c, d, x, y] else [x, y, c, d])) p r := by
  match p with
  | [] | [_] => cases h
  | x :: y :: p => exact ⟨x, y, p, h⟩
attribute [local irreducible] nat
variable (ha : okA u ϖ.VT = true)
include ha
theorem hb : bitOk ϖ.VT u.bv = true := by simp only [okA, Bool.and_eq_true] at ha; exact ha.1.1
theorem bit_inv {b i k p} (h : Rn B ϖ (bitv u.bv b i k) p r) : ∃ t : Bool, Rn B ϖ (k (if t then 1 else 0)) p r := ⟨_, bitv_inv (hb ha) h⟩
theorem opn_inv {k p} (h : Rn B ϖ (opn u k) p r) : ∃ e rt hr sp an p, Opn B u.hA e rt hr sp an ∧ Rn B ϖ (k an sp) p r := by
  obtain ⟨⟨e, e'⟩, p, h⟩ := in2_inv h; obtain ⟨rt, p, h⟩ := in2_inv h; obtain ⟨o, m, h⟩ := call_inv h
  obtain ⟨x, h⟩ := enfz (c := Q.of (2 ^ 64) * vw ϖ.VT u.vh e + 0) (form_inv h); obtain ⟨y, h⟩ := enfz h; obtain rfl : e' = 0 := y
  obtain ⟨hr, p, h⟩ := in2_inv h; obtain ⟨sp, p, h⟩ := in2_inv h; obtain ⟨an, z, h⟩ := hs2_inv h
  refine ⟨e, rt, hr, sp, an, p, ⟨Nat.lt_pow_two_of_testBit _ fun i l => ?_, _, ⟨o, m, rfl⟩, z⟩, h⟩
  simp only [okA, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ha
  by_cases g : 128 ≤ i; exact BitVec.getLsbD_of_ge e i g
  have := hi_bit e (i - 64) (by omega) 128
  rw [dotV, add_zero, vw, if_neg ha.1.2, mul_eq_zero, or_iff_right (by decide)] at x
  rw [← Q.apl_congr _ _ ha.2, show Q.apl _ e 128 = 0 from x, show i - 64 + 64 = i by omega, decide_eq_true (by omega), Bool.true_and] at this
  exact this.symm.trans (by simp [Q.bit, show (0 : Q) = 0#128 from rfl])
theorem up_inv {w k} : ∀ n i a p, Rn B ϖ (up u w n i a k) p r → ∃ l y p, l.length = n ∧ Clm B u.hS l a y ∧ Rn B ϖ (k y) p r
  | 0, _, a, p, h => ⟨[], a, p, rfl, rfl, h⟩
  | n + 1, i, a, p, h => by
    rw [up] at h; obtain ⟨t, h⟩ := bit_inv ha h; obtain ⟨x, y, p, h⟩ := mux_inv h; obtain ⟨z, e, h⟩ := hs2_inv h; obtain ⟨l, v, p, g, c, h⟩ := up_inv n _ _ _ h
    exact ⟨(t, x, y) :: l, v, p, by simp [g], ⟨z, by cases t <;> simpa [p2, h0, c2, cst] using e, c⟩, h⟩
variable {e rt hr sp an} (o : Opn B u.hA e rt hr sp an)
include o
theorem near_inv {a w i k p} (h : Rn B ϖ (near u an sp a w i k) p r) : Near (UpB B u) a an ∧ ∃ p, Rn B ϖ k p r := by
  obtain ⟨l, y, p, g, c, h⟩ := up_inv ha _ _ _ _ h; obtain ⟨t, h⟩ := bit_inv ha h; obtain ⟨x, h⟩ := tie_inv h; obtain ⟨z, h⟩ := tie_inv (sum2_inv h)
  refine ⟨?_, p, h⟩; cases t
  · exact .inl (z.resolve_left (by decide))
  · exact .inr ⟨⟨e, rt, hr, sp, l⟩, o, g, x.resolve_left (by decide) ▸ c⟩
theorem slots_inv {b k} {G : Q × Q → Prop} : ∀ n i z s y p l, (∀ j < n, ∀ D a w, Hsh B u.hI D (pr s (2 * j + 1)) w → Hsh B u.hI D a (pr s (2 * j)) → Near (UpB B u) a an → G w) →
    Ch (0, 0) (Hsh B u.hI) l y → (∀ w ∈ l, G w) → Rn B ϖ (slots u true an sp b n i z s y k) p r → ∃ l y p, Ch (0, 0) (Hsh B u.hI) l y ∧ (∀ w ∈ l, G w) ∧ Rn B ϖ (k y) p r
  | 0, _, _, _, y, p, l, _, c, g, h => ⟨l, y, p, c, g, h⟩
  | n + 1, i, _, s, _, _, l, q, c, g, h => by
    have d : ∀ a j, pr (s.drop (2 * a)) j = pr s (j + a) := fun a j => by simp only [pr, List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 3 <;> omega
    have d0 : ∀ s, p2 s = pr s 0 := fun s => by simp [p2, pr, h0, cst]
    rw [slots] at h; obtain ⟨z, p, h⟩ := fresh_inv h; obtain ⟨t, h⟩ := bit_inv ha h; obtain ⟨D, p, h⟩ := in2_inv h; obtain ⟨a, p, h⟩ := in2_inv h
    obtain ⟨v, p, h⟩ := near_inv ha o h; obtain ⟨x, e1, h⟩ := hit_inv h; obtain ⟨e2, h⟩ := tie_inv h
    rw [word, if_pos rfl] at h; obtain ⟨w, e3, h⟩ := hit_inv h; obtain ⟨y, c, h⟩ := push_inv c h
    refine slots_inv n _ _ _ _ _ _ (fun j m => ?_) c ?_ h
    · rw [show s.drop (if true then 4 else 2) = s.drop (2 * 2) from rfl, d, d]; exact q (j + 1) (by omega)
    · cases t; exact g
      rw [d0, d 1] at e3; rw [e2.resolve_left (by decide), d0] at e1; exact List.forall_mem_cons.2 ⟨q 0 (by omega) _ _ _ e3 e1 v, g⟩
theorem kid_inv {π n0} {N : NF π n0} {c fd k p} (R : Regd N ϖ.VT c) (f : c.fds = [fd]) (n : c.ns = 2) (h : Rn B ϖ (kid u c fd an sp k) p r) :
    ∃ x a y p, Hsh B u.hI x a y ∧ Near (UpB B u) a an ∧ Acc B ϖ N c [] [y.1, y.2] ∧ Rn B ϖ (k x y) p r := by
  obtain ⟨x, p, h⟩ := in2_inv h; obtain ⟨a, p, h⟩ := in2_inv h; obtain ⟨z, p, h⟩ := inp_inv h; obtain ⟨v, p, h⟩ := near_inv ha o h; obtain ⟨y, g, h⟩ := hit_inv h
  obtain ⟨_, p, w, -, h⟩ := child_inv (S := [y.1, y.2]) R (.inl ⟨f, rfl⟩) n.symm h; exact ⟨x, a, y, p, g, v, w, h⟩
omit o
theorem steps_inv {k} {G : Q × Q → Prop} : ∀ n i z f c d y p l, (f = 1 → ∀ x, In (Hsh B u.hI) c x ∨ In (Hsh B u.hI) d x → G x) →
    Ch (0, 0) (Hsh B u.hI) l y → (∀ w ∈ l, G w) → Rn B ϖ (steps u n i z f c d y k) p r → ∃ l y p, Ch (0, 0) (Hsh B u.hI) l y ∧ (∀ w ∈ l, G w) ∧ Rn B ϖ (k y) p r
  | 0, _, _, _, _, _, y, p, l, _, c, g, h => ⟨l, y, p, c, g, h⟩
  | n + 1, i, _, f, c, d, _, _, l, q, w, g, h => by
    rw [steps] at h; obtain ⟨z, p, h⟩ := fresh_inv h; obtain ⟨a, h⟩ := bit_inv ha h; obtain ⟨b, h⟩ := bit_inv ha h; obtain ⟨t, h⟩ := bit_inv ha h
    obtain ⟨v, p, h⟩ := in2_inv (sum2_inv h); obtain ⟨x, p, h⟩ := in2_inv h; obtain ⟨y, e0, h⟩ := hit_inv h
    obtain ⟨e1, h⟩ := tie_inv h; obtain ⟨e2, h⟩ := tie_inv h; obtain ⟨e3, h⟩ := nu1_inv h; obtain ⟨e4, h⟩ := nu1_inv h; obtain ⟨s, w, h⟩ := push_inv w (sum3_inv (sum3_inv h))
    have : (if a then 1 else 0) + (if b then 1 else 0) + 0 = (1 : Q) → G x ∧ ∀ x, In (Hsh B u.hI) v x ∨ In (Hsh B u.hI) (c.1 + d.1 + y.1, c.2 + d.2 + y.2) x → G x := fun j => by
      have q := q (e3.resolve_left fun z => one_ne_zero (j.symm.trans z)); cases a <;> cases b
      · exact absurd j (by decide)
      · cases e2.resolve_left (by decide); simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact ⟨q _ (.inr (.top e0)), fun _ m => q _ (m.elim (fun m => .inr (.low e0 m)) .inl)⟩
      · cases e1.resolve_left (by decide); simp only [add_right_comm _ d.1, add_right_comm _ d.2, CharTwo.add_self_eq_zero, zero_add]
        exact ⟨q _ (.inl (.top e0)), fun _ m => q _ (m.imp_left (.low e0))⟩
      · exact absurd j (by decide)
    refine steps_inv n _ _ _ _ _ _ _ _ (fun j => (this j).2) w ?_ h
    cases t; exact g
    exact List.forall_mem_cons.2 ⟨(this (e4.resolve_left (by decide))).1, g⟩
variable {π n0} {N : NF π n0} {c fd p} (R : Regd N ϖ.VT c) (f : c.fds = [fd])
include R f
theorem txtB_inv (h : Rn B ϖ (txtB u true c fd) p r) : r.length = c.ns ∧ Acc B ϖ N c [] r ∧ GlueB (0, 0) (Hsh B u.hI) (UpB B u) (ϖ.x 1, ϖ.x 2) (cellsU r) := by
  rw [txtB] at h; obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h; rw [List.nil_append] at h; obtain ⟨_, p, v, -, h⟩ := child_inv R (.inl ⟨f, rfl⟩) l h
  obtain ⟨_, _, _, sp, an, p, o, h⟩ := opn_inv ha h; obtain ⟨b, p, -, h⟩ := inps_inv _ _ _ h
  obtain ⟨L, y, p, g, q, h⟩ := slots_inv (G := fun w => ∃ D a v s, (v, s) ∈ cellsU S ∧ Hsh B u.hI D s w ∧ Hsh B u.hI D a v ∧ Near (UpB B u) a an) ha o _ _ _ _ _ _ []
    (fun j m D a w x y z => ⟨D, a, _, _, List.mem_map.2 ⟨j, List.mem_range.2 (l ▸ m), rfl⟩, x, y, z⟩) .nil nofun h
  obtain ⟨rfl, j⟩ := fin_inv h; exact ⟨l, v, L, y, an, g, j, q⟩
theorem txtM_inv {z} (n : c.ns = 2) (h : Rn B ϖ (txtM u z c fd) p r) : (∀ j < 2, Acc B ϖ N c [] [(pr r j).1, (pr r j).2]) ∧ GlueM (0, 0) (Hsh B u.hI) (UpB B u) (ϖ.x 1, ϖ.x 2) (pr r 0) (pr r 1) := by
  rw [txtM] at h; obtain ⟨_, _, _, sp, an, p, o, h⟩ := opn_inv ha h
  obtain ⟨c0, a0, y0, p, g0, v0, w0, h⟩ := kid_inv ha o R f n h; obtain ⟨c1, a1, y1, p, g1, v1, w1, h⟩ := kid_inv ha o R f n h
  obtain ⟨L, y, p, g, q, h⟩ := steps_inv ha _ _ _ _ _ _ _ _ [] (fun _ _ => id) .nil nofun h
  obtain ⟨rfl, j⟩ := fin_inv h
  exact ⟨fun | 0, _ => w0 | 1, _ => w1, L, y, an, c0, a0, c1, a1, g, j, g0, g1, v0, v1, q⟩
end ChainGlue
open ChainGlue
theorem clientB {σ P} {A : Adv σ} {s c fd u sf tv B π n0} {N : NF π n0} (k : checkB P A s c fd u true sf = true) (R : Regd N P.view c) (e : c.fds = [fd]) (W : Client) (pub) (r : P.Sat (wd W pub)) (t : P.Tru tv (wd W pub))
    (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : let S := P.rdS sf (wd W pub)
    S.length = c.ns ∧ Acc B ⟨P.view, tv, pub⟩ N c [] S ∧ GlueB (0, 0) (Hsh B u.hI) (UpB B u) (pub 1, pub 2) (cellsU S) := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, Option.map_eq_some_iff] at k
  obtain ⟨⟨wf, ha⟩, a, x, rfl⟩ := k
  exact txtB_inv (ϖ := ⟨P.view, tv, pub⟩) ha R e (sym_ok (tb_ok wf W pub r t hB) (txtB_sim (fun c => by simp [cst, ev, atom]) u true c fd) s a.1 a.2 x)
theorem clientM {σ P} {A : Adv σ} {s c fd u z sf tv B π n0} {N : NF π n0} (k : checkM P A s c fd u z sf = true) (R : Regd N P.view c) (e : c.fds = [fd]) (W : Client) (pub) (r : P.Sat (wd W pub)) (t : P.Tru tv (wd W pub))
    (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : let S := P.rdS sf (wd W pub)
    c.ns = 2 ∧ (∀ j < 2, Acc B ⟨P.view, tv, pub⟩ N c [] [(pr S j).1, (pr S j).2]) ∧ GlueM (0, 0) (Hsh B u.hI) (UpB B u) (pub 1, pub 2) (pr S 0) (pr S 1) := by
  simp only [checkM, Bool.and_eq_true, decide_eq_true_eq, Option.map_eq_some_iff] at k
  obtain ⟨⟨⟨wf, ha⟩, n⟩, a, x, rfl⟩ := k
  exact ⟨n, txtM_inv (ϖ := ⟨P.view, tv, pub⟩) ha R e n (sym_ok (tb_ok wf W pub r t hB) (txtM_sim (fun c => by simp [cst, ev, atom]) u z c fd) s a.1 a.2 x)⟩
#print axioms clientB
#print axioms clientM
end TowerProofs.SlotProgramsModel
