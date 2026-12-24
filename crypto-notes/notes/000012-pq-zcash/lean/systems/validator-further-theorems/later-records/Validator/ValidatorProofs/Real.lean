import Validator.Statement
import Validator.ValidatorProofs.Serial
import Validator.ValidatorProofs.GFmt
import Validator.ValidatorProofs.Trans
/-! V reads only blocks that are real calls. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
namespace RealCalls
open SealLevels CallFormat
def SetUp (p : Pt) : Prop := p[0]! < 32 ∧ p[1]! % 2 = 1 ∧ (p.drop 20).take 5 = ascii "tk   "
/-- Neither a first call of the role tk nor a later call whose link is no digest of g. -/
def Own (g : Log) (p : Pt) : Prop := ¬ SetUp p ∧ (p[0]! < 32 → p[1]! % 2 = 0 → ∃ q a, g q = some a ∧ (p.drop 8).take 32 = lab a)
variable {g g' : Log} (A : ∀ p (j : Fin 512), Own g p → j < blocks p → (g p).map (· j) = (g' p).map (· j))
def Ro (c : Str) : Prop := c.length = 40 ∧ (c.drop 12).take 5 ≠ ascii "tk   "
theorem ros : (Ro rNx ∧ Ro rNr ∧ Ro rRec ∧ Ro rQ ∧ Ro rQa) ∧ ∀ r < 4, Ro (rZ.getD r []) := by unfold Ro; decide +kernel
theorem ros' : ∀ r ∈ ["c.pid", "br", "hm", "pm", "id", "ty a"], Ro (role r) := by unfold Ro; decide +kernel
def St0 (g : Log) (f : ℕ) (c : Str) : Prop := (f = 0 ∧ ∃ q a, g q = some a ∧ c = (a 0).1.take 40) ∨ f = 1 ∧ Ro c
theorem bl_gpt {a f r i c d} (ha : a < 32) (hf : St0 g f c) (hd : d.length ≤ 80) :
    (Own g (gpt a f r i c d) ∧ 1 ≤ blocks (gpt a f r i c d)) ∧ Own g (gpt a (f + 2) r 0 c d) ∧ 512 ≤ blocks (gpt a (f + 2) r 0 c d) := by
  have hc : c.length = 40 := hf.elim (fun ⟨_, _, _, _, e⟩ => e ▸ cv_len _) (·.2.1)
  have l : ∀ f i, (gpt a f r i c d).length = 128 := fun _ _ => by simp [gpt, zf, hc]; omega
  have x : ∀ f i, (gpt a f r i c d)[0]! < 32 := fun _ _ => (Nat.mod_le _ _).trans_lt ha
  have w : ∀ f i, ((gpt a f r i c d).drop 20).take 5 = (c.drop 12).take 5 := fun _ _ => by
    rw [show 20 = 8 + 12 from rfl, ← List.drop_drop, gpt_8, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  simp only [Own, blocks, SetUp, l, x, if_true, w, true_and]
  rcases hf with ⟨rfl, q, y, e, rfl⟩ | ⟨rfl, -, y⟩
  exacts [⟨⟨⟨fun u => (by decide : ¬ (0 : Byte) % 2 = 1) u.1, fun _ _ => ⟨q, y, e, cv_lab ..⟩⟩, le_rfl⟩,
      ⟨fun u => (by decide : ¬ (2 : Byte) % 2 = 1) u.1, fun _ _ => ⟨q, y, e, cv_lab ..⟩⟩, le_rfl⟩,
    ⟨⟨⟨fun u => y u.2, fun _ u => ((by decide : ¬ (1 : Byte) % 2 = 0) u).elim⟩, le_rfl⟩, ⟨fun u => y u.2, fun _ u => ((by decide : ¬ (3 : Byte) % 2 = 0) u).elim⟩, le_rfl⟩]
def Kd (k j : ℕ) : Prop := k % 256 ≠ 2 ∨ j = 0
instance (k j) : Decidable (Kd k j) := by unfold Kd; infer_instance
theorem bl_gp {k h j b i C D} (hb : b < 32) (u : Kd k j) : (Own g (gp k h j b i C D) ∧ 1 ≤ blocks (gp k h j b i C D)) ∧ 256 ≤ blocks (gp 2 h 0 b i C D) := by
  have l : ∀ k j, (gp k h j b i C D).length = 128 := fun _ _ => by simp [gp, fit_len]
  have x : ∀ k j, ¬ (gp k h j b i C D)[0]! < 32 := fun _ _ u => by have : (b + 32) % 256 < 32 := u; omega
  simp only [Own, blocks, SetUp, l, x, if_false, ne_eq, not_true]
  refine ⟨⟨⟨fun m => m.1, nofun⟩, ?_⟩, le_rfl⟩
  · split_ifs with y z
    exacts [by decide, (u.elim (· (congrArg Fin.val y)) fun e => z (e ▸ rfl)).elim, le_rfl]
include A
theorem via {α : Type} {p n} (h : Own g p ∧ n ≤ blocks p) (n0 : 0 < n) {f f' : Ans → Option α}
    (e : ∀ a a' : Ans, (∀ j : Fin 512, j < n → a j = a' j) → g p = some a → f a = f' a') :
    (g p).bind f = (g' p).bind f' := by
  have := fun (j : Fin 512) (l : j < n) => A p j h.1 (l.trans_le h.2)
  cases x : g p <;> cases y : g' p <;> simp only [x, y] at this
  exacts [rfl, (nomatch this 0 n0), (nomatch this 0 n0), e _ _ (fun j l => Option.some.inj (this j l)) x]
theorem go {α : Type} {a} (ha : a < 32) (t : Pt × List Pt → Ans → Option α) : ∀ k i f r c p d o, St0 g f c → p.length ≤ 80 →
    ((gbGo g a k i f r c p d o).bind fun z => (g z.1).bind (t z)) = (gbGo g' a k i f r c p d o).bind fun z => (g' z.1).bind (t z)
  | 0, _, _, _, _, _, _, _, x, z => via A (bl_gpt (i := 0) ha x z).2 (by decide) fun _ _ e _ => congrArg _ (funext fun j => e j j.2)
  | k + 1, _, _, _, _, _, _, _, x, z => by
    simp only [gbGo, Option.bind_assoc]
    exact via A (bl_gpt ha x z).1 one_pos fun a a' e u => e 0 one_pos ▸ go ha t k _ _ _ _ _ _ _ (.inl ⟨rfl, _, _, u, rfl⟩) (List.length_take_le _ _)
theorem gb_eq {α : Type} {a ro} (ha : a < 32) (l : Ro ro) (s) (t : Pt × List Pt → Ans → Option α) :
    ((gb g a ro s).bind fun z => (g z.1).bind (t z)) = (gb g' a ro s).bind fun z => (g' z.1).bind (t z) :=
  go A ha t _ _ _ _ _ _ _ _ (.inr ⟨rfl, l⟩) (by simp; omega)
theorem dig_eq {a ro} (ha : a < 32) (l : Ro ro) (s n) : ByteValidator.dig g a ro s n = ByteValidator.dig g' a ro s n := by
  simp only [ByteValidator.dig, Option.map_eq_bind]; exact gb_eq A ha l _ _
theorem zc_eq {r} (h : r < 4) : zc g r = zc g' r := funext₂ fun _ _ => congrArg _ (dig_eq A (by decide) (ros.2 r h) _ _)
theorem zid_eq : zid g = zid g' := by funext; simp only [zid, zc_eq A (r := 3) (by decide)]
theorem add_eq : FS.add g = FS.add g' := by
  funext; simp only [FS.add, nrStep, dig_eq A (a := 1) (by decide) ros.1.2.1, dig_eq A (a := 1) (by decide) ros.1.2.2.1]
theorem zf2_eq (f) : ∀ i w l, zf2 g f i w l = zf2 g' f i w l
  | _, _, _ :: _ :: l => by simp only [zf2, zc_eq A (r := 2) (by decide), zf2_eq f _ _ l]
  | _, _, [_] => by simp only [zf2, zc_eq A (r := 2) (by decide)]
  | _, _, [] => rfl
theorem mines_eq (c net s) : ∀ fs xs, mines c net g s fs xs = mines c net g' s fs xs
  | [], _ => rfl
  | _ :: fs, _ :: xs => by simp only [mines, mine, zid_eq A, dig_eq A (a := 1) (by decide) ros.1.1, mines_eq c net s fs xs]
  | _ :: _, [] => rfl
theorem led_eq (c net) : LS.step c net g = LS.step c net g' ∧ LS.init c g = LS.init c g' :=
  ⟨by funext; simp only [LS.step, mines_eq A, grow, shut, FS.close, add_eq A, zf2_eq A, zc_eq A (r := 0) (by decide), zc_eq A (r := 1) (by decide)],
    by simp only [LS.init, files0, nrOf, dig_eq A (a := 1) (by decide) ros.1.2.1]⟩
theorem rnds_eq (hd stub no d0) : ∀ n, rnds g hd stub no d0 n = rnds g' hd stub no d0 n
  | 0 => rfl
  | n + 1 => by rw [rnds, rnds, rnds_eq hd stub no d0 n]; exact congrArg _ (funext fun _ => gb_eq A (by decide) ros.1.2.2.2.1 _ _)
theorem ac_eq : acOf g = acOf g' := funext₂ fun _ _ => congrArg _ (congrArg (List.foldlM · _ _) (funext₂ fun _ _ => gb_eq A (by decide) ros.1.2.2.2.2 _ _))
theorem sd {k h j i C D} (u : Kd k j) : SealLevels.dig g (gp k h j 0 i C D) = SealLevels.dig g' (gp k h j 0 i C D) := by
  simp only [SealLevels.dig, Option.map_eq_bind]
  exact via A (bl_gp (by decide) u).1 one_pos fun _ _ e _ => congrArg (fun x : Wd 64 => some (x.1.take 32)) (e 0 one_pos)
section
local notation "Q" t:max => Tm.eval g t = Tm.eval g' t
theorem tm {k h j i a b c} (u : Kd k j) (x : Q a) (y : Q b) (z : Q c) : Q (.call k h j i a b c) := by simp only [Tm.eval, x, y, z, sd A u]
theorem leaves {k} (u : Kd k 0) : ∀ i l, (∀ t ∈ l, Q t) → ∀ t ∈ Tm.leaves k i l, Q t
  | _, [], _ => nofun
  | _, [_], h => List.forall_mem_singleton.2 (tm A u (h _ (by simp)) rfl rfl)
  | _, [_, _], h => List.forall_mem_singleton.2 (tm A u (h _ (by simp)) (h _ (by simp)) rfl)
  | _, _ :: _ :: _ :: l, h => List.forall_mem_cons.2 ⟨tm A u (h _ (by simp)) (h _ (by simp)) (h _ (by simp)), leaves u _ l fun _ m => h _ (by simp [m])⟩
theorem up {k} (u : Kd k 0) (ht) : ∀ i l, (∀ t ∈ l, Q t) → ∀ t ∈ Tm.up k ht i l, Q t
  | _, [], _ => nofun
  | _, [_], h => List.forall_mem_singleton.2 (tm A u rfl (h _ (by simp)) rfl)
  | _, _ :: _ :: l, h => List.forall_mem_cons.2 ⟨tm A u rfl (h _ (by simp)) (h _ (by simp)), up u ht _ l fun _ m => h _ (by simp [m])⟩
theorem top {k} (u : Kd k 0) : ∀ f ht l, (∀ t ∈ l, Q t) → Q (Tm.top k f ht l)
  | _, _, [], _ => by rw [Tm.top]; exact tm A u rfl rfl rfl
  | _, _, [_], h => by rw [Tm.top]; exact h _ (.head _)
  | 0, _, _ :: _ :: _, _ => rfl
  | f + 1, _, _ :: _ :: _, h => top u f _ _ (up A u _ _ _ h)
theorem tree {k} (u : Kd k 0) (l) (h : ∀ t ∈ l, Q t) : Q (Tm.tree k l) := top A u _ _ _ (leaves A u _ _ h)
omit A in
theorem chunks : ∀ n s, ∀ t ∈ Tm.chunks n s, Q t
  | 0, _ => nofun
  | n + 1, _ => List.forall_mem_cons.2 ⟨rfl, chunks n _⟩
theorem bytes {k} (u : Kd k 0) (s) : Q (Tm.bytes k s) := tree A u _ (chunks _ _)
theorem f0_eq (k : Kit0) : k.f0 g = k.f0 g' := by
  have : ∀ t (u : List Str), Q (k.f0Of (.raw t) (u.map .raw)) := fun t u => tree A (.inr rfl) _ (by
    simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    exact ⟨rfl, rfl, rfl, chunks _ _, chunks _ _, fun _ _ => rfl, rfl, chunks _ _⟩)
  simp only [Kit0.f0, bytes A (.inr rfl), this]
theorem check_eq (c) (f : Raws) : f.check c g = f.check c g' := by
  have d := fun r m => dig_eq A (a := 1) (by decide) (ros' r m)
  have t : Br0.tyOf c g = Br0.tyOf c g' := by funext; simp only [Br0.tyOf, d "pm" (by decide), d "id" (by decide)]
  have u : ∀ (k : Kit0) x, Q (k.fdOf (.raw x)) := fun _ _ => tm A (.inr rfl) rfl (bytes A (.inr rfl) _) rfl
  have : Br0.check c g = Br0.check c g' := by
    funext; simp only [Br0.check, f0_eq A, u, t, d "br" (by decide), d "ty a" (by decide), gb_eq A (a := 3) (by decide) (ros' "hm" (by decide))]
  simp only [Raws.check, d "c.pid" (by decide), this]
theorem sid_eq (fd aty e l) : Q (Tm.sid fd aty e l) :=
  tm A (by decide) (tm A (by decide) rfl (bytes A (by decide) _) (tree A (by decide) _ (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => bytes A (by decide) _,
    fun _ m => List.eq_of_mem_replicate m ▸ rfl⟩))) (tree A (by decide) _ (List.forall_mem_map.2 fun _ _ =>
    tm A (.inl (by decide)) (bytes A (by decide) _) (by split; exacts [bytes A (by decide) _, rfl]) rfl)) (bytes A (by decide) _)
end
theorem drain_eq : ∀ n st ix b, drain g n st ix b = drain g' n st ix b
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => by simp only [drain, sd A (k := 1) (j := 0) (by decide), drain_eq n]
theorem col_eq (l q) : ∀ n f h c, colDig g l q n f h c = colDig g' l q n f h c
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => by simp only [colDig, sd A (k := 4 + 16 * l) (.inl (by omega)), col_eq l q n]
variable (sid : Str) (l : ℕ)
theorem cols_eq (nb) : ∀ qs s, readCols g sid l nb qs s = readCols g' sid l nb qs s
  | [], _ => rfl
  | _ :: qs, _ => by simp only [readCols, col_eq A, cols_eq nb qs]
theorem climb1_eq (ht wd) : ∀ d s, climb1 g sid l ht wd d s = climb1 g' sid l ht wd d s
  | [], _ => by rw [climb1, climb1]
  | [_], _ => by simp only [climb1, alone, node, sd A (k := 5 + 16 * l) (.inr rfl)]
  | _ :: y :: d, _ => by rw [climb1, climb1]; simp only [alone, node, sd A (k := 5 + 16 * l) (.inr rfl), climb1_eq ht wd d, climb1_eq ht wd (y :: d)]
theorem climb_eq : ∀ n ht wd d s, climb g sid l n ht wd d s = climb g' sid l n ht wd d s
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, _, _ => by simp only [climb, climb1_eq A, climb_eq n]
theorem grind_eq {α : Type} {b n} (hb : b < 32) (hn : n < 1022) (f0 f1 ix st buf) (t : V → Str → Option α) : ∀ m c,
    ((grind g b n f0 f1 ix st buf m c).bind fun a => t (coins a n) (lab a)) = (grind g' b n f0 f1 ix st buf m c).bind fun a => t (coins a n) (lab a)
  | 0, _ => rfl
  | m + 1, c => by
    simp only [grind, Option.bind_assoc]
    refine via A ((bl_gp hb (by decide)).imp_left And.left) (by decide) fun a a' e _ => ?_
    have x : coins a n = coins a' n := congrArg (fun bl : Array Str => tab n fun i => F.word bl[(i + 3) / 4]! (if i = 0 then 2 else (i + 3) % 4))
      (congrArg Array.ofFn (funext fun j => congrArg _ (e _ ((Nat.mod_le _ _).trans_lt (by omega)))))
    rw [ground, ground, x, e 0 (by decide)]
    split
    · rw [Option.bind_some, Option.bind_some, lab, lab, x, e 0 (by decide)]
    · exact grind_eq hb hn f0 f1 ix st buf t m _
theorem run_eq {α : Type} (e : XP α) : ∀ c, e.run g sid c = e.run g' sid c := by
  induction e with
  | round b n f0 f1 k ih =>
    intro c
    simp only [XP.run, ih]
    exact if_ctx_congr .rfl (fun h => congrArg _ (funext fun r => grind_eq A h.1 h.2.1 _ _ _ _ _
      (fun x y => (k x).run g' sid {c with nb := r.2, st := y, ix := c.ix + 1, buf := [], rooted := false}) _ _)) fun _ => rfl
  | _ => intro c; simp only [XP.run, drain_eq A, sd A (k := 9) (j := 0) (by decide), openc, cols_eq A, climb_eq A, *]
theorem arnds_eq (aty x) : ∀ n, arnds g aty x n = arnds g' aty x n
  | 0 => rfl
  | n + 1 => by
    simp only [arnds, arnds_eq aty x n, Option.map_eq_bind]; exact congrArg _ (funext fun _ => gb_eq A (by decide) ros.1.2.2.2.2 _ _)
theorem all {X : Type} (M : Mods X) (c fl r bs) : (mkV M).run c fl r g bs = (mkV M).run c fl r g' bs := by
  have a : octets g = octets g' := funext fun _ => congrArg (List.mapM · _) (funext fun _ => by simp only [octet, rnds_eq A])
  have b : ∀ fl : Files X, mkItem c fl g = mkItem c fl g' := fun _ => by funext; simp only [mkItem, ac_eq A]
  have b : ∀ fl : Files X, itemsOf c fl g = itemsOf c fl g' := fun _ => by funext; simp only [itemsOf, b]
  have d : ∀ fl, sealV M fl g = sealV M fl g' := fun _ => by funext; simp only [sealV, sid_eq A, XP.verify, run_eq A]
  have e : ∀ ru, more c fl.net ru g = more c fl.net ru g' := fun _ => by funext; unfold more; rw [zid_eq A]
  have t : apx g = apx g' := by funext; simp only [apx, arnds_eq A]
  have f : VS.step M c fl g = VS.step M c fl g' := by funext; simp only [VS.step, proofs, a, b, d, e, t, (led_eq A _ _).1]
  simp only [mkV, after, VS.init, f, (led_eq A _ ⟨[]⟩).2]
theorem allU (c f r bs) : theU.run c f r g bs = theU.run c f r g' bs :=
  congrArg₂ Option.bind (check_eq A c f) (funext fun _ => congrArg (Option.map _) (all A theM c f.load r bs))
end RealCalls
theorem reals : Reals theU := fun c f r bs => ⟨(Sq.allU c f r bs).1, fun _ _ A => RealCalls.allU (fun p j _ => A p j) c f r bs⟩
end ByteValidator
