import SignerRow.CipherInterface
import RowVerifier.IdealCipherLog
/-! From BLAKE3's cipher, asked both ways, to the random function on the slice: weights of point sets. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField Sq
open BlakeCipher (ρ rho1)
attribute [local irreducible] fK fD
abbrev Pt := (Out × Out) × Out
abbrev Cw := Ci Out Out
/-- the function on the slice that a cipher gives -/
def fo (ω : Cw) (z : In) : Out := fn ff ω (emb z)
noncomputable def cF (U : Finset Pt) : Finset ro.Ω := {f | ∀ p ∈ U, On p.1 → f (prj p.1) = p.2}
theorem mC {U ω} : ω ∈ cn ff U ↔ ∀ p ∈ U, fn ff ω p.1 = p.2 := (mem_cn ff).trans (Ideal.mem_con _)
theorem mF {U f} : f ∈ cF U ↔ ∀ p ∈ U, On p.1 → f (prj p.1) = p.2 := by simp only [cF, mem_filter, mem_univ, true_and]
theorem cF_ins {U z y} : cF (insert (emb z, y) U) = {f ∈ cF U | f z = y} := Finset.ext fun f => by rw [mem_filter, mF, mF, forall_mem_insert, and_comm]; exact and_congr_right fun _ => ⟨(· rfl), fun e _ => e⟩
theorem cF_off {U} {p : Pt} (n : ¬ On p.1) : cF (insert p U) = cF U := Finset.ext fun f => by rw [mF, mF, forall_mem_insert]; exact and_iff_right (n · |>.elim)
theorem cF_new {U : Finset Pt} {z} (h : ∀ p ∈ U, p.1 ≠ emb z) (y) : (#(cF U) : ℝ) = Fintype.card Out * #{f ∈ cF U | f z = y} := by
  have u : ∀ f ∈ cF U, ∀ v, update f z v ∈ cF U := fun f m v => mF.2 fun p a o => (update_of_ne (fun e => h p a (o.symm.trans (congrArg emb e))) ..).trans (mF.1 m p a o)
  rw [← card_univ, ← Nat.cast_mul, ← card_product]
  exact congrArg _ (card_nbij' (fun f => (f z, update f z y)) (fun x => update x.2 z x.1) (fun f m => mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨u f m y, update_self z y f⟩⟩) (fun x m => u _ (mem_filter.1 (mem_product.1 m).2).1 _)
    (fun f _ => by simp) fun x m => by simp [← (mem_filter.1 (mem_product.1 m).2).2])
theorem rr : 0 < Fintype.card Out - 2 ^ 133 ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - 2 ^ 133 : ℕ) := by
  rw [cO]; set_option exponentiation.threshold 600 in norm_num [BlakeCipher.ρ]
theorem N0 : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
theorem cn_new {U : Finset Pt} {p : Pt} (l : #U ≤ 2 ^ 133) (h : ∀ e ∈ U, e.1 ≠ p.1) : (#(cn ff (insert p U)) : ℝ) ≤ ρ / Fintype.card Out * #(cn ff U) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ N0]
  exact (mul_le_mul_of_nonneg_left rr.2 (by positivity)).trans ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast ptc ff U p.1 p.2 l h) (zero_le_one.trans rho1)))
theorem on_le (b : Out) : (#{s : Out | On (b, s)} : ℝ) ≤ 1 / 2 ^ 192 * Fintype.card Out := by
  have : #{s : Out | On (b, s)} ≤ #((univ : Finset (Leaf.Dg × K)).image fun p => (p.1, cT p.2)) := card_le_card fun x m => mem_image.2 ⟨(x.1, x.2.c), mem_univ _, congrArg (·.2) (mem_filter.1 m).2⟩
  refine (Nat.cast_le.2 (this.trans card_image_le)).trans_eq ?_
  rw [card_univ, Fintype.card_prod, cO, cD, cK, ← pow_add, Nat.cast_pow, Nat.cast_pow, show 512 = 192 + (256 + 64) from rfl, pow_add _ 192]; field_simp; norm_num
theorem any_le {Ω} (A : Finset Ω) {X : Ω → Prop} (E : Out → Ω → Prop) [∀ s, DecidablePred (E s)] (b) (e : ∀ ω, X ω → ∃ s, On (b, s) ∧ E s ω) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ s, On (b, s) → (#{ω ∈ A | E s ω} : ℝ) ≤ c / Fintype.card Out * #A) : (#{ω ∈ A | X ω} : ℝ) ≤ c / 2 ^ 192 * #A := by
  refine le_trans (Nat.cast_le.2 ((card_le_card (t := ({s | On (b, s)} : Finset _).biUnion fun s => {ω ∈ A | E s ω}) fun ω x => have ⟨x, y⟩ := mem_filter.1 x; have ⟨s, u, v⟩ := e ω y; mem_biUnion.2 ⟨s, mem_filter.2 ⟨mem_univ _, u⟩, mem_filter.2 ⟨x, v⟩⟩).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun s m => h s (mem_filter.1 m).2).trans ((nsmul_eq_mul ..).trans_le ((mul_le_mul_of_nonneg_right (on_le b) (by positivity)).trans_eq ?_))
  have := N0.ne'; field_simp
/-- X under the cipher weighs at most Y under the function, m points on from U -/
def Tr (m : ℕ) (U : Finset Pt) (X : Cw → Prop) (Y : ro.Ω → ℝ) : Prop := ∀ w : ℝ, 0 ≤ w → #(cn ff U) ≤ w * #(cF U) → (#{ω ∈ cn ff U | X ω} : ℝ) ≤ w * ρ ^ m * ∑ f ∈ cF U, Y f
/-- at most n more points, all on the slice -/
def Ext (U : Finset Pt) (n : ℕ) (V : Finset Pt) : Prop := U ⊆ V ∧ #V ≤ #U + n ∧ ∀ p ∈ V, p ∈ U ∨ On p.1
theorem Ext.trans {U V W a b} (h : Ext U a V) (g : Ext V b W) : Ext U (b + a) W := ⟨h.1.trans g.1, by have := h.2.1; have := g.2.1; omega, fun p m => (g.2.2 p m).elim (h.2.2 p) .inr⟩
def sqs (f : ro.Ω) (z : In) (y : Out) : Cell := (y, f (SQ.sq z y.1 0), f (SQ.sq z y.1 1), f (SQ.sq z y.1 2))
/-- a new point of the slice under the block b meets the cipher's value y -/
def Dv (U : Finset Pt) (b y : Out) (f : ro.Ω) : Prop := ∃ s, On (b, s) ∧ (∀ p ∈ U, p.1 ≠ (b, s)) ∧ f (prj (b, s)) = ff (b, s) y
namespace Tr
variable {m : ℕ} {U : Finset Pt} {X X' : Cw → Prop} {Y Y' : ro.Ω → ℝ} {α : Type}
theorem mono {m'} (h : Tr m U X Y) (l : m ≤ m') (a : ∀ ω ∈ cn ff U, X' ω → X ω) (b : ∑ f ∈ cF U, Y f ≤ ∑ f ∈ cF U, Y' f) (c : ∀ f, 0 ≤ Y f) : Tr m' U X' Y' := fun w w0 i =>
  (Nat.cast_le.2 (card_le_card fun ω x => have x := mem_filter.1 x; mem_filter.2 ⟨x.1, a ω x.1 x.2⟩)).trans ((h w w0 i).trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rho1 l) w0) b
    (sum_nonneg fun ω _ => c ω) (mul_nonneg w0 (pow_nonneg (zero_le_one.trans rho1) _))))
theorem add (h : Tr m U X Y) (g : Tr m U X' Y') : Tr m U (fun ω => X ω ∨ X' ω) fun ω => Y ω + Y' ω := fun w w0 i => by
  rw [sum_add_distrib, mul_add]; refine le_trans ?_ (add_le_add (h w w0 i) (g w w0 i))
  rw [← Nat.cast_add]; exact Nat.cast_le.2 ((card_le_card fun ω x => by simp only [mem_filter, mem_union] at x ⊢; tauto).trans (card_union_le ..))
theorem part {b : ℝ} (b0 : 0 ≤ b) (h : (#{ω ∈ cn ff U | X ω} : ℝ) ≤ b * #(cn ff U)) : Tr 0 U X fun _ => b := fun w w0 i =>
  h.trans ((mul_le_mul_of_nonneg_left i b0).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring))
theorem leaf (P : Prop) : Tr 0 U (fun _ => P) fun _ => if P then 1 else 0 := part (by split <;> norm_num) (by by_cases P <;> simp [*])
theorem bad (l : #U ≤ 2 ^ 133) (b y) : Tr 0 U (fun ω => Dv U b y (fo ω)) fun _ => ρ / 2 ^ 192 := have r0 := zero_le_one.trans rho1; part (by positivity) <| any_le _ (fun s ω => _ ∧ fo ω _ = _) b (fun _ => id) r0 fun s o => by
  by_cases n : ∀ p ∈ U, p.1 ≠ (b, s); swap; · rw [filter_false_of_mem fun _ _ x => n x.1, card_empty, Nat.cast_zero]; positivity
  exact le_trans (Nat.cast_le.2 (card_le_card fun ω x => have x := mem_filter.1 x; mC.2 ((forall_mem_insert ..).2 ⟨(congrArg (fn ff ω) o.symm).trans x.2.2, mC.1 x.1⟩))) (cn_new (p := ((b, s), ff (b, s) y)) l n)
theorem dev (b y) : ∑ f ∈ cF U, (if Dv U b y f then 1 else 0 : ℝ) ≤ ∑ _f ∈ cF U, 1 / 2 ^ 192 := by
  rw [sum_boole, sum_const, nsmul_eq_mul, mul_comm]; refine any_le _ (fun s (f : ro.Ω) => _ ∧ f _ = _) b (fun _ => id) zero_le_one fun s o => ?_
  by_cases n : ∀ p ∈ U, p.1 ≠ (b, s); swap; · rw [filter_false_of_mem fun _ _ x => n x.1, card_empty, Nat.cast_zero]; positivity
  rw [cF_new (z := prj (b, s)) (o.symm ▸ n) (ff (b, s) y), ← mul_assoc, one_div_mul_cancel N0.ne', one_mul]; exact Nat.cast_le.2 (card_le_card fun f x => mem_filter.2 ((mem_filter.1 x).imp_right (·.2)))
theorem one (z) (l : #U ≤ 2 ^ 133) {X : Out → _ → Prop} {Y : Out → _ → ℝ} (y0 : ∀ e f, 0 ≤ Y e f) (h : ∀ y V, Ext U 1 V → Tr m V (X y) (Y y)) : Tr (m + 1) U (fun ω => X (fo ω z) ω) fun f => Y (f z) f := fun w w0 i => by
  have r0 := zero_le_one.trans rho1
  rw [← sum_fiberwise (g := (· z)), mul_sum]
  refine fiber_bound _ (fo · z) univ _ (fun _ _ => mem_univ _) fun y _ => le_trans (Nat.cast_le.2 (card_le_card fun ω x => ?_))
    ((h y (insert (emb z, y) U) ⟨subset_insert .., card_insert_le .., (forall_mem_insert ..).2 ⟨.inr rfl, fun _ => .inl⟩⟩ (ρ * w) (by positivity) ?_).trans_eq ?_)
  · obtain ⟨u, rfl⟩ := mem_filter.1 x; have u := mem_filter.1 u; exact mem_filter.2 ⟨mC.2 ((forall_mem_insert ..).2 ⟨rfl, mC.1 u.1⟩), u.2⟩
  · by_cases f : ∀ e ∈ U, e.1 ≠ emb z
    · refine (cn_new l f).trans ((mul_le_mul_of_nonneg_left i (by positivity)).trans_eq ?_); rw [cF_ins, cF_new f y]; have := N0.ne'; field_simp
    push Not at f; obtain ⟨e, u, f⟩ := f
    by_cases c : (emb z, y) ∈ U
    · rw [insert_eq_of_mem c]; exact i.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w0 rho1) (by positivity))
    · rw [eq_empty_of_forall_notMem (s := cn ff (insert (emb z, y) U)) fun ω x => have x := (forall_mem_insert ..).1 (mC.1 x); c ((Prod.ext f ((x.2 e u).symm.trans ((congrArg _ f).trans x.1)) : e = (emb z, y)) ▸ u), card_empty, Nat.cast_zero]; positivity
  · rw [cF_ins, sum_congr rfl fun f x => by rw [← (mem_filter.1 x).2]]; ring
theorem off (l : #U ≤ 2 ^ 133) (ent : Out → Pt) {X : Out → _ → Prop} {Y : Out → _ → ℝ} (y0 : ∀ e f, 0 ≤ Y e f) (h : ∀ c, ¬ On (ent c).1 → (∀ x ∈ U, x.1 ≠ (ent c).1) → Tr m (insert (ent c) U) (X c) (Y c)) :
    Tr (m + 1) U (fun ω => ∃ c, fn ff ω (ent c).1 = (ent c).2 ∧ (¬ On (ent c).1 ∧ ∀ x ∈ U, x.1 ≠ (ent c).1) ∧ X c ω) fun f => av (Y · f) := fun w w0 i => by
  have r0 := zero_le_one.trans rho1
  simp only [av, ← sum_div]; rw [sum_comm, sum_div, mul_sum]
  refine le_trans (Nat.cast_le.2 ((card_le_card (t := univ.biUnion fun c => {ω ∈ cn ff (insert (ent c) U) | (¬ On (ent c).1 ∧ ∀ x ∈ U, x.1 ≠ (ent c).1) ∧ X c ω}) fun ω x => ?_).trans card_biUnion_le)) ?_
  · obtain ⟨x, c, e, u⟩ := mem_filter.1 x; exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mC.2 ((forall_mem_insert ..).2 ⟨e, mC.1 x⟩), u⟩⟩
  rw [Nat.cast_sum]; refine sum_le_sum fun c _ => ?_
  by_cases g : ¬ On (ent c).1 ∧ ∀ x ∈ U, x.1 ≠ (ent c).1; swap
  · rw [filter_false_of_mem fun ω _ x => g x.1, card_empty, Nat.cast_zero]; exact mul_nonneg (by positivity) (div_nonneg (sum_nonneg fun _ _ => y0 ..) (by positivity))
  refine le_trans (Nat.cast_le.2 (card_le_card fun ω x => mem_filter.2 ((mem_filter.1 x).imp_right (·.2)))) ((h c g.1 g.2 (ρ / Fintype.card Out * w) (by positivity) ?_).trans_eq ?_) <;> rw [cF_off g.1]
  exacts [(cn_new l g.2).trans ((mul_le_mul_of_nonneg_left i (by positivity)).trans_eq (mul_assoc ..).symm), by ring]
theorem sq (z y) (l : #U + 2 ≤ 2 ^ 133) {X : Cell → _ → Prop} {Y : Cell → _ → ℝ} (y0 : ∀ e f, 0 ≤ Y e f) (h : ∀ c V, c.1 = y → Ext U 3 V → Tr m V (X c) (Y c)) : Tr (m + 3) U (fun ω => X (sqs (fo ω) z y) ω) fun f => Y (sqs f z y) f :=
  one _ (by omega) (X := fun a ω => X (y, a, _) ω) (Y := fun a f => Y (y, a, _) f) (fun _ _ => y0 ..) fun a _ u => one _ (by have := u.2.1; omega) (X := fun b ω => X (y, a, b, _) ω) (Y := fun b f => Y (y, a, b, _) f) (fun _ _ => y0 ..) fun b _ v =>
    one _ (by have := (u.trans v).2.1; omega) (X := fun c => X (y, a, b, c)) (Y := fun c => Y (y, a, b, c)) (fun _ => y0 _) fun _ _ w => h _ _ rfl ((u.trans v).trans w)
theorem ask (z) (l : #U + 4 ≤ 2 ^ 133) {X : Cell → _ → Prop} {Y : Cell → _ → ℝ} (y0 : ∀ e f, 0 ≤ Y e f) (h : ∀ c V, Ext U 4 V → Tr m V (X c) (Y c)) : Tr (m + 4) U (fun ω => X (SQ.cell (fo ω) z) ω) fun f => Y (SQ.cell f z) f :=
  one z (by omega) (X := fun y ω => X (sqs (fo ω) z y) ω) (Y := fun y f => Y (sqs f z y) f) (fun _ _ => y0 ..) fun _ _ u => sq _ _ (by have := u.2.1; omega) y0 fun _ _ _ v => h _ _ (u.trans v)
theorem prog {φ d} {p : OP In Ent α} (o : Only φ p d) {X : α → _ → _ → Prop} {Y : α → _ → _ → ℝ} (y0 : ∀ b D f, 0 ≤ Y b D f) : ∀ U D, #U + 4 * d ≤ 2 ^ 133 → (∀ b D V, Ext U (4 * d) V → Tr m V (X b D) (Y b D)) →
    Tr (m + 4 * d) U (fun ω => X (p.run (ro.ans (fo ω))) (ro.log (fo ω) p D) ω) fun f => Y (p.run (ro.ans f)) (ro.log f p D) f := by
  induction o with
  | ret => exact fun U D _ h => (h _ D U ⟨Subset.rfl, by omega, fun _ => .inl⟩).mono (by omega) (fun _ _ => id) le_rfl (y0 _ _)
  | @ask z k n _ _ ih =>
    exact fun U D l h => ask z (U := U) (by omega) (X := fun c ω => X ((k (z, c)).run (ro.ans (fo ω))) (ro.log (fo ω) (k (z, c)) (insert (z, c) D)) ω)
      (Y := fun c f => Y ((k (z, c)).run (ro.ans f)) (ro.log f (k (z, c)) (insert (z, c) D)) f) (fun _ _ => y0 ..) fun c V u => ih _ V _ (by have := u.2.1; omega) fun b D W v => h b D W (u.trans v)
end Tr
abbrev Qy := (Out × Out) ⊕ (Out × Out)
abbrev En := (Out × Out) × Cell
variable (f : ro.Ω) (T : Finset Pt)
/-- the simulator: T = the points off the slice so far, c = a coin -/
noncomputable def at1 (x : Out × Out) (c : Out) : En := (x, if On x then SQ.cell f (prj x) else sqs f (prj x) (if h : ∃ p ∈ T, p.1 = x then h.choose.2 else c))
noncomputable def pt1 (b y c : Out) : Out × Out := if h : ∃ p ∈ T, p.1.1 = b ∧ ff p.1 y = p.2 then h.choose.1 else (b, if h : ∃ s, On (b, s) ∧ f (prj (b, s)) = ff (b, s) y then h.choose else c)
noncomputable def sm : Qy → Out → En
  | .inl x, c => at1 f T x c
  | .inr q, c => let x := pt1 f T q.1 q.2 c; at1 f T x (ff x q.2)
noncomputable def nxT (e : En) : Finset Pt := if On e.1 then T else insert (e.1, e.2.1) T
def Kn (U : Finset Pt) : Prop := T ⊆ U ∧ ∀ p ∈ U, p ∈ T ∨ On p.1
variable {f T} {m : ℕ} {U : Finset Pt} (l : #U + 4 ≤ 2 ^ 133) (k : Kn T U) {P : En → Cw → Prop} {Y : En → ro.Ω → ℝ} {B : ℝ} (b0 : 0 ≤ B) (y0 : ∀ e f, B ≤ Y e f ∧ Y e f ≤ B + 1) (h : ∀ e V, #V ≤ #U + 4 → Kn (nxT T e) V → Tr m V (P e) (Y e))
theorem Kn.ext {n V} (k : Kn T U) (u : Ext U n V) : Kn T V := ⟨k.1.trans u.1, fun p a => (u.2.2 p a).elim (k.2 p) .inr⟩
include l k b0 y0 h
theorem Tr.new {x v} (n : ¬ On x) : Tr (m + 3) (insert (x, v) U) (fun ω => P (x, sqs (fo ω) (prj x) v) ω) fun f => Y (x, sqs f (prj x) v) f := have c := card_insert_le (x, v) U
  Tr.sq _ _ (by omega) (X := fun c => P (x, c)) (Y := fun c => Y (x, c)) (fun _ _ => b0.trans (y0 ..).1) fun _ V e u => h _ V (by have := u.2.1; omega) <| by
    rw [nxT, if_neg n, e]; exact Kn.ext ⟨insert_subset_insert _ k.1, (forall_mem_insert ..).2 ⟨.inl (mem_insert_self ..), fun p a => (k.2 p a).imp_left mem_insert_of_mem⟩⟩ u
theorem Tr.known_pt {x} (o : On x ∨ ∃ p ∈ T, p.1 = x) (g : Out → Out) : Tr (m + 4) U (fun ω => P (x, sqs (fo ω) (prj x) (fn ff ω x)) ω) fun f => av fun c => Y (at1 f T x (g c)) f := by
  have z := fun e f => b0.trans (y0 e f).1
  unfold at1; by_cases n : On x <;> simp only [n, if_true, if_false]
  · exact (Tr.ask _ l (X := fun c => P (x, c)) (Y := fun c => Y (x, c)) (fun _ => z _) fun _ V u => h _ V u.2.1 (by rw [nxT, if_pos n]; exact k.ext u)).mono le_rfl (fun ω _ y => by rwa [← congrArg (fn ff ω) n] at y) (sum_le_sum fun _ _ => (av_const _).ge) fun _ => z ..
  · have o := o.resolve_left n; simp only [dif_pos o]; obtain ⟨a, b⟩ := o.choose_spec; generalize o.choose = p at a b; subst b
    have := Tr.new l k b0 y0 h (v := p.2) n; rw [insert_eq_of_mem (k.1 a)] at this
    exact this.mono (by omega) (fun ω u y => mC.1 u p (k.1 a) ▸ y) (sum_le_sum fun _ _ => (av_const _).ge) fun _ => z ..
theorem Tr.fresh (ent : Out → Pt) : Tr (m + 4) U (fun ω => ∃ c, fn ff ω (ent c).1 = (ent c).2 ∧ ¬ (On (ent c).1 ∨ ∃ p ∈ T, p.1 = (ent c).1) ∧ P ((ent c).1, sqs (fo ω) (prj (ent c).1) (ent c).2) ω) fun f => av fun c => Y (at1 f T (ent c).1 (ent c).2) f :=
  have z := fun e f => b0.trans (y0 e f).1
  (Tr.off (by omega) ent (Y := fun c f => Y (at1 f T (ent c).1 (ent c).2) f) (fun _ _ => z ..) fun c n u => by
    simp only [at1, if_neg n, dif_neg fun (⟨p, a, b⟩ : ∃ p ∈ T, p.1 = _) => u p (k.1 a) b]; exact Tr.new l k b0 y0 h n).mono le_rfl
    (fun _ _ => .imp fun c => .imp_right (.imp_left fun n => ⟨(n <| .inl ·), fun p a e => n ((k.2 p a).symm.imp (e ▸ ·) (⟨p, ·, e⟩))⟩)) le_rfl fun _ => av_nn fun _ => z ..
theorem Tr.pick (q) : Tr (m + 4) U (fun ω => P ((SC.cip ff).ans ω q) ω) fun f => (av fun c => Y (sm f T q c) f) + (ρ + 1) / 2 ^ 192 := by
  have r0 := zero_le_one.trans rho1; have z := fun e f => b0.trans (y0 e f).1
  have up : ∀ {g : ro.Ω → ℝ}, ∑ f ∈ cF U, g f ≤ ∑ f ∈ cF U, (g f + (ρ + 1) / 2 ^ 192) := sum_le_sum fun _ _ => le_add_of_nonneg_right (by positivity)
  obtain x | ⟨b, y⟩ := q
  · by_cases o : On x ∨ ∃ p ∈ T, p.1 = x
    exacts [(Tr.known_pt l k b0 y0 h o id).mono le_rfl (fun _ _ => id) up fun _ => av_nn fun _ => z .., (Tr.fresh l k b0 y0 h (x, ·)).mono le_rfl (fun ω _ y => ⟨_, rfl, o, y⟩) up fun _ => av_nn fun _ => z ..]
  have iv : ∀ ω ∈ cn ff U, ∀ p ∈ U, p.1.1 = b → ff p.1 y = p.2 → src ω (.inr (b, y)) = p.1 := fun ω u p a e t => by
    subst e; exact Prod.ext rfl (Equiv.Perm.inv_eq_iff_eq.2 ((ff p.1).injective (t.trans (mC.1 u p a).symm)))
  have vi : ∀ ω : Cw, fn ff ω (b, (ω b)⁻¹ y) = ff (b, (ω b)⁻¹ y) y := fun ω => congrArg _ ((ω b).apply_symm_apply y)
  simp only [sm, pt1]; split
  · next o => obtain ⟨a, e, t⟩ := o.choose_spec; exact (Tr.known_pt l k b0 y0 h (.inr ⟨_, a, rfl⟩) fun _ => _).mono le_rfl (fun ω u x => iv ω u _ (k.1 a) e t ▸ x) up fun _ => av_nn fun _ => z ..
  next o =>
  have dv : ∀ {g g' : ro.Ω → Out → En} {r}, r ≤ ρ / 2 ^ 192 → (∀ f ∈ cF U, ¬ Dv U b y f → g f = g' f) → ∑ f ∈ cF U, ((av fun c => Y (g f c) f) + r) ≤ ∑ f ∈ cF U, ((av fun c => Y (g' f c) f) + (ρ + 1) / 2 ^ 192) := fun {g g' r} s e => by
    simp only [add_div, ← add_assoc]; rw [sum_add_distrib (g := fun _ => 1 / _)]
    refine le_trans (sum_le_sum fun f u => ?_) (sum_add_distrib.trans_le (add_le_add_right (Tr.dev b y) _))
    split; swap; · rw [e f u ‹_›, add_zero]; exact add_le_add_right s _
    have := (av_le fun c => (y0 (g f c) f).2).trans (av_const _).le; have := (av_const _).ge.trans (av_le fun c => (y0 (g' f c) f).1); linarith
  have cd : ∀ f ∈ cF U, ¬ Dv U b y f → ∀ s, On (b, s) ∧ f (prj (b, s)) = ff (b, s) y → ((b, s), ff (b, s) y) ∈ U := fun f u n s t => by_contra fun x => n ⟨s, t.1, fun p a e => x ((Prod.ext e ((mF.1 u p a (e ▸ t.1)).symm.trans ((congrArg (f <| prj ·) e).trans t.2)) : p = ((b, s), ff (b, s) y)) ▸ a), t.2⟩
  by_cases H : ∃ s, On (b, s) ∧ ((b, s), ff (b, s) y) ∈ U
  · obtain ⟨s, n, a⟩ := H
    obtain e | ⟨ω, u⟩ := (cn ff U).eq_empty_or_nonempty
    · exact (Tr.leaf False).mono (Nat.zero_le _) (fun _ u => (notMem_empty _ (e ▸ u)).elim) (sum_le_sum fun _ _ => (if_neg id).trans_le (add_nonneg (av_nn fun _ => z ..) (by positivity))) fun _ => (if_neg id).ge
    refine (Tr.known_pt l k b0 y0 h (.inl n) fun _ => ff (b, s) y).mono le_rfl (fun ω u x => (show src ω _ = (b, s) from iv ω u _ a rfl rfl) ▸ x) ((sum_congr rfl fun _ _ => (add_zero _).symm).trans_le (dv (by positivity) fun f v d => ?_)) fun _ => av_nn fun _ => z ..
    have t : ∃ s, On (b, s) ∧ f (prj (b, s)) = ff (b, s) y := ⟨s, n, mF.1 v _ a n⟩
    simp only [dif_pos t, show t.choose = s from congrArg (·.2) ((iv ω u _ (cd f v d _ t.choose_spec) rfl rfl).symm.trans (iv ω u _ a rfl rfl))]
  refine ((Tr.fresh l k b0 y0 h fun c => ((b, c), ff (b, c) y)).add ((Tr.bad (by omega) b y).mono (Nat.zero_le _) (fun _ _ => id) le_rfl fun _ => by positivity)).mono le_rfl (fun ω u x => ?_)
    (dv le_rfl fun f v d => by simp only [dif_neg fun (⟨s, t⟩ : ∃ s, On (b, s) ∧ _) => H ⟨s, t.1, cd f v d s t⟩]) fun _ => add_nonneg (av_nn fun _ => z ..) (by positivity)
  have e : ∀ p ∈ U, p.1 = (b, (ω b)⁻¹ y) → ff p.1 y = p.2 := fun p a e => (e ▸ vi ω).symm.trans (mC.1 u p a)
  by_cases n : On (b, (ω b)⁻¹ y)
  exacts [.inr ⟨_, n, fun p a t => H ⟨_, n, (Prod.ext t (t ▸ e p a t).symm : p = ((b, _), ff (b, _) y)) ▸ a⟩, (congrArg (fn ff ω) n).trans (vi ω)⟩, .inl ⟨_, vi ω, (·.elim n fun ⟨p, a, t⟩ => o ⟨p, a, congrArg (·.1) t, e p (k.1 a) t⟩), vi ω ▸ x⟩]
#print axioms Tr.pick
#print axioms Tr.prog
end TowerProofs.SqueezeOracle
