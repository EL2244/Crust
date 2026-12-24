import NextBlock.Proofs.LeafInterface
import NextBlock.Proofs.GroundRounds
import NextBlock.Proofs.GroupStrings
import Acceptance.AcceptanceProofs.Leaf
/-! All groups of a form, its presses, its items. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.SealProver
open Q.Sure
section
attribute [local irreducible] H two
theorem sh_tip (b : GS) (x : Stmt) (i) (lf : ℕ → Str) (c : H (b.c x i) = lf (x.g % 8)) (s : ∀ h, b.sib i h = nd i lf h (x.g % 8 / 2 ^ h ^^^ 1)) :
    b.sh x i 3 = tip i (nd i lf 2 0) (nd i lf 2 1) (b.no i) := by
  have t : ∀ h < 3, x.g.testBit h = (x.g % 8).testBit h := fun h l => by rw [show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true l, Bool.true_and]
  simp -implicitDefEqProofs only [GS.sh, c, s, t 0 (by omega), t 1 (by omega), t 2 (by omega)]
  have := Nat.mod_lt x.g (by omega : 0 < 8)
  generalize x.g % 8 = j at *
  interval_cases j <;> simp -implicitDefEqProofs only [nd, tip, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceXor, Nat.reduceMul, Nat.reduceAdd,
    Nat.add_zero, Nat.reduceEqDiff, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, pow_zero, pow_one, Nat.div_one, Nat.zero_div, Nat.mul_zero, Nat.zero_add]
theorem nd_len {i lf} (l : ∀ j, (lf j).length = 64) : ∀ h j, (nd i lf h j).length = 64
  | 0, _ => l _
  | _ + 1, _ => H_len _
end
theorem slice {α : Type} (f : ℕ → α) (n k) : (((List.range n).map f).drop (8 * k)).take 8 = (List.range (min 8 (n - 8 * k))).map fun j => f (8 * k + j) :=
  List.ext_getElem (by simp) fun _ _ _ => by simp
variable {T : Tables} {n : ℕ} {ys : ℕ → Gr}
def hdOf (ys : ℕ → Gr) (k : ℕ) : Str := (ys (8 * k)).x.ty ++ ((ys (8 * k)).x.nx ++ (ys (8 * k)).x.nr)
theorem oct_get {k j} (l : j < 8 ∧ 8 * k + j < n) : let y := ys (8 * k + j); (octA T n ys k)[j]? = some (y, H ((y.gs T [] default default).c y.x 0)) := by
  have : j < min 8 (n - 8 * k) := by omega
  rw [octA, Array.getElem?_eq_getElem (by rwa [tab_size]), ← getElem!_pos, tab_get _ this]
theorem word_eq (y : Gr) (co sb no) : ∀ i, wordAt T y co (H ((y.gs T [] default default).c y.x 0)) i = H ((y.gs T co sb no).c y.x i)
  | 0 => rfl
  | i + 1 => by rw [wordAt, word_eq y co sb no i]; rfl
theorem lf_len (k co i j) : (lfA T (octA T n ys k) co i j).length = 64 := by
  by_cases l : j < 8 ∧ 8 * k + j < n
  · rw [lfA, oct_get l, Option.elim_some, word_eq _ _ default default]; exact H_len _
  · rw [lfA, Array.getElem?_eq_none (by rw [octA, tab_size]; omega)]; rfl
attribute [local irreducible] grind octA in
theorem octs_sure (o : FormOk T n ys) {g ms} : ∀ m, 8 * m < n + 8 →
    (octs T n ys m).Sure Dry (fun l h _ => l.length = m ∧ ∀ k < m, RO T k (hdOf ys k) (lfA T (octA T n ys k)) 7 l[k]!.1 h ∧ l[k]!.2 = octA T n ys k) (m * 2 ^ 38) g ms
  | 0, _ => here ⟨rfl, nofun⟩
  | m + 1, l => by
    obtain ⟨-, f, -, e, -⟩ := o.2 (8 * m) (by omega)
    have ln := f.2.1
    have : (ys (8 * m)).x.n < 4096 := f.1.2.2.2.2.2.1
    simp only [Stmt.fill, List.map, List.cons.injEq] at ln
    simp only [octs, grindA_eq, Q.bind_assoc, Q.bind, getElem!_def, oct_get (k := m) (j := 0) (n := n) (by omega), Nat.add_zero]
    simp only [← getElem!_def]
    refine ((octs_sure o m (by omega)).bind (n' := 2 ^ 38) fun u h ms _ _ v => ((grind_sure (Tables.ok_of _ o.1.1) o.1.2.1 ⟨Nat.two_pow_pos 32, le_rfl⟩ (by omega)
      (by simp [ln]) 7 le_rfl).bind (n' := 0) fun s h' _ gr _ r => here ⟨by simp [v.1], fun k c => ?_⟩).le (by norm_num)).le (Nat.succ_mul _ _).ge
    by_cases d : k = m
    · subst d; rw [show ∀ s, (u ++ [s])[k]! = s by simp [← v.1]]; exact ⟨r, rfl⟩
    · rw [show ∀ s, (u ++ [s])[k]! = u[k]! by simp [List.getElem?_append_left (show k < u.length by omega)]]; exact (v.2 k (by omega)).imp_left (.mono gr)
attribute [local irreducible] octs octA GM Dry Q.Sure H msg nd good col two frame le zero upto Tables.cn GS.c GS.sh ColOk Tables.gw Tables.okW in
theorem _root_.ByteValidator.form_sure : FormS := fun T n ys g ms o => by
  refine ((octs_sure o _ (by omega)).bind (n' := 0) fun l h _ _ _ ⟨_, v⟩ => here fun g lg => ?_).le (Nat.add_zero _).le
  obtain ⟨⟨⟨-, l2, -, l4⟩, a, r1, r3, r4⟩, eY⟩ := v (g / 8) (by omega)
  have og := oct_get (T := T) (ys := ys) (k := g / 8) (j := g % 8) (n := n) (by omega)
  rw [Nat.div_add_mod] at og
  have yg : l[g / 8]!.2[g % 8]!.1 = ys g := by rw [eY, getElem!_def, og]
  have k := Tables.ok_of _ o.1.1
  have ft : ∀ j < n, ∀ s as : Str, s.length = 420 → ((ys j).x.fill s as).Fits := fun j l s as e => by
    have f := (o.2 j l).2.1
    have ln := f.2.1
    simp only [Stmt.fill, List.map, List.cons.injEq] at ln
    exact ⟨f.1, by simp [Stmt.fill, ln, e], f.2.2⟩
  refine ⟨⟨l2, by rw [Nat.mul_div_cancel_left _ (by omega)], by rw [← yg]; rfl⟩, fun as => ⟨fun ac => ?_, fun h' gr => ?_⟩⟩
  · obtain ⟨y, f, xg, -⟩ := o.2 g lg
    simp only [stsOf, yg]
    rw [eY]
    generalize l[g / 8]!.1 = s at *
    refine made' k y (fun j l => (r4 j l).1) r3 o.1.2.2 (congrArg (·[7]!) f.2.1) l4 (fun i h => nd_len (lf_len _ _ _) _ _) fun j l => ?_
    have := (r4 j l).2 []
    rw [List.append_nil] at this
    refine this.trans (congrArg (fun s => (H s).take 60) (Eq.symm ?_))
    refine (GS.sh_eq (x := (ys g).x) _ (by exact ⟨rfl, rfl⟩) j 3).trans (sh_tip _ _ _ _ ?_ fun h => ?_)
    swap; · rw [xg]; rfl
    rw [xg, lfA, og, Option.elim_some, word_eq _ _ default default]
    refine congrArg H (c_congr (ys g).x (by exact ⟨rfl, rfl, rfl, rfl⟩) j fun m u => ?_)
    simp only [Gr.gs, List.take_take, min_eq_left (upto_le u)]
  · obtain ⟨m, e⟩ : ∃ m, min 8 (n - 8 * (g / 8)) = m + 1 := ⟨min 8 (n - 8 * (g / 8)) - 1, by omega⟩
    have l0 : 8 * (g / 8) < n := by omega
    have d : ∀ j < 8, (8 * (g / 8) + j) / 8 = g / 8 := fun j _ => by omega
    obtain ⟨rs, dd, r1, r2⟩ := r1 (ys (8 * (g / 8))).x.deps []
    generalize hs : stsOf _ _ _ = st
    have s : ∀ j < 8, st (8 * (g / 8) + j) = (ys (8 * (g / 8) + j)).x.fill l[g / 8]!.1.2.1 (as (8 * (g / 8) + j)) := fun j u => by rw [← hs, stsOf, d j u]
    have hd : ((List.range (min 8 (n - 8 * (g / 8)))).map fun j => st (8 * (g / 8) + j)).headD default = (ys (8 * (g / 8))).x.fill l[g / 8]!.1.2.1 (as (8 * (g / 8))) := by
      rw [e, List.range_succ_eq_map]; exact s 0 (by omega)
    refine ⟨⟨(List.range (min 8 (n - 8 * (g / 8)))).map fun j => st (8 * (g / 8) + j), rs⟩, ?_, (congrArg _ r2).trans r3⟩
    rw [octet, slice, hd, if_pos]
    · exact congrArg (Option.map _) ((Sq.rnds' ..).mono gr (List.append_nil l[g / 8]!.1.2.1 ▸ r1 :))
    obtain ⟨-, -, -, b0, b⟩ := o.2 _ l0
    refine ⟨⟨ft _ l0 _ _ l2, by simp; omega, by simp [Stmt.fill, b0]⟩, fun z u => ?_⟩
    obtain ⟨q, w⟩ := List.mem_zipIdx' (x := z.1) (i := z.2) u
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at q w
    obtain ⟨-, -, c0, -, c⟩ := o.2 (8 * (g / 8) + z.2) (by omega)
    rw [w, s _ (by omega)]
    exact ⟨⟨c.1.trans b.1.symm, c.2.1.trans b.2.1.symm, c.2.2.1.trans b.2.2.1.symm, c.2.2.2.trans b.2.2.2.symm⟩, rfl, c0⟩
end ByteValidator.SealProver
#print axioms ByteValidator.form_sure
