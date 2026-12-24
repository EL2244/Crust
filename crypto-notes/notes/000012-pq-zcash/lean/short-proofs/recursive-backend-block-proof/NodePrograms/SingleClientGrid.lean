import NodePrograms.BlakeAdderRows
import NodePrograms.RowPolynomials
import TerminalNodeLayer
/-! The program layer's grid for a program (one client): KL.Rel gives the rows and true BLAKE3 calls. -/
set_option linter.deprecated false
namespace NodeLayerPrograms
open SampledLists SampledLists.TerminalLayers SampledLists.BuiltInstances Finset
open Leaf hiding ev
open TowerProofs (Q)
noncomputable instance : Algebra Z2 Q := ZMod.algebra Q 2
noncomputable instance instFintypeQ : Fintype Q := Fintype.ofEquiv _ (BitVec.equivFin (m := 128)).toEquiv.symm
def num : (l : List ℕ) → Grid l → ℕ
  | [], _ => 0
  | a :: l, c => num l c.2 * (a + 1) + c.1
def sz : List ℕ → ℕ
  | [] => 1
  | a :: l => sz l * (a + 1)
def exn : ℕ → List ℕ → ℕ → ℕ
  | s, a :: l, d + 1 => exn (s * (a + 1)) l d
  | s, _, _ => s
theorem expo_num : ∀ l s c, expo l (exn s l) c = s * num l c
  | [], _, _ => rfl
  | a :: l, s, c => by simp only [expo, exn, num, expo_num l]; ring
theorem sum_mul' (f : ℕ → Q) (h) : ∀ n, ∑ u ∈ range (n * h), f u = ∑ a ∈ range n, ∑ b ∈ range h, f (a * h + b)
  | 0 => by simp
  | n + 1 => by rw [add_mul, one_mul, sum_range_add, sum_mul' f h n, sum_range_succ]
theorem sum_num : ∀ l (f : ℕ → Q), ∑ c, f (num l c) = ∑ u ∈ range (sz l), f u
  | [], f => by rw [TerminalLayers.sum_nil]; simp [num, sz]
  | a :: l, f => by
    rw [TerminalLayers.sum_cons, sz, sum_mul', ← sum_num l fun u => ∑ b ∈ range (a + 1), f (u * (a + 1) + b)]
    simp only [num, Finset.sum_range]
theorem num_lt : ∀ l c, num l c < sz l
  | [], _ => one_pos
  | a :: l, c => by have := num_lt l c.2; have := c.1.2; rw [num, sz]; nlinarith
theorem num_inj : ∀ l, (num l).Injective
  | [], _, _, _ => rfl
  | a :: l, c, c', e => by
    have p := dm (j := num l c.2) (mem_range.2 c.1.2)
    have q := dm (j := num l c'.2) (mem_range.2 c'.1.2)
    rw [show _ + _ = _ + _ from e] at p
    exact Prod.ext (Fin.ext (p.2.symm.trans q.2)) (num_inj l (p.1.symm.trans q.1))
theorem num_sur : ∀ l, ∀ u < sz l, ∃ c, num l c = u
  | [], _, h => ⟨(), (Nat.lt_one_iff.1 h).symm⟩
  | a :: l, u, h => by
    obtain ⟨c, e⟩ := num_sur l (u / (a + 1)) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
    exact ⟨(⟨u % (a + 1), Nat.mod_lt _ (by omega)⟩, c), (congrArg (· * _ + _) e).trans (Nat.div_add_mod' ..)⟩
def org : ∀ l, Grid l
  | [] => ()
  | _ :: l => (0, org l)
theorem num_org : ∀ l, num l (org l) = 0
  | [] => rfl
  | _ :: l => by simp [num, org, num_org l]
theorem bv_ex (n) (f : ℕ → Bool) : ∃ x : BitVec n, ∀ i < n, x.getLsbD i = f i := by
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih => obtain ⟨x, h⟩ := ih; exact ⟨.cons (f n) x, fun i e => by rw [BitVec.getLsbD_cons]; split; simp [*]; exact h i (by omega)⟩
noncomputable def bv (n f) := (bv_ex n f).choose
noncomputable def bq (f : ℕ → Bool) : Q := bv 128 f
theorem bq_bit (f) : ∀ i < 128, (bq f).bit i = f i := (bv_ex ..).choose_spec
def zb (b : Bool) : Z2 := if b then 1 else 0
theorem zb_xor (a b) : zb (a ^^ b) = zb a + zb b := by revert a b; decide
theorem apl_sum (m) (x : Q) : ∀ n, Q.apl m x n = ∑ b ∈ range n, m b * algebraMap Z2 Q (zb (x.bit b))
  | 0 => rfl
  | n + 1 => by rw [Q.apl, sum_range_succ, apl_sum m x n]; cases x.bit n <;> simp [zb]
theorem zb_dec (c : Z2) : zb (decide (c = 1)) = c := by revert c; decide
theorem indX : LinearIndependent Z2 fun t : Fin 128 => Q.of (2 ^ t.1) := Fintype.linearIndependent_iff.2 fun c h t => by
  obtain ⟨x, e⟩ : ∃ x : Q, ∀ i < 128, x.bit i = decide (TerminalLayers.ext c i = 1) := ⟨_, bq_bit _⟩
  have : x = 0 := by
    rw [← Q.apl_id x, apl_sum, Finset.sum_range, ← h]
    exact sum_congr rfl fun i _ => by rw [e i i.2, zb_dec, ext_val, Algebra.smul_def, mul_comm]
  rw [← ext_val c, ← zb_dec (TerminalLayers.ext c t), ← e t t.2, this]; exact congrArg zb BitVec.getLsbD_zero
/-- xors of rotated, masked, shifted words -/
inductive Ex | w (n : ℕ) | x (a b : Ex) | r (a : Ex) (k : ℕ) | m (a : Ex) | s (a : Ex) | o
def Ex.val (z : ℕ → BlakeCompression.W) : Ex → BlakeCompression.W
  | w n => z n
  | x a b => a.val z ^^^ b.val z
  | r a k => (a.val z).rotateLeft k
  | m a => a.val z &&& 0x7fffffff#32
  | s a => a.val z <<< 1
  | o => 0
def Ex.fm {Φ} [Add Φ] [Zero Φ] (f : ℕ → ℕ → Φ) : Ex → ℕ → Φ
  | w n, u => f n u
  | x a b, u => a.fm f u + b.fm f u
  | r a k, u => a.fm f ((u + 32 - k % 32) % 32)
  | m a, u => if u < 31 then a.fm f u else 0
  | s a, u => if u < 1 then 0 else a.fm f (u - 1)
  | o, _ => 0
def adE (TR NU j : ℕ) : Ex × Ex × Ex := let h := j / 24; let g := j % 24 / 6; let s := fun h k => Ex.w (sti TR NU h ((GI.getD (j / 24 % 2 * 4 + g) []).getD k 0))
  let m := fun e => Ex.w (8 + (SCH.getD (h / 2) []).getD (h % 2 * 8 + 2 * g + e) 0); let t1 := Ex.w (TR + 208 + 8 * h + 2 * g); let t2 := Ex.w (TR + 209 + 8 * h + 2 * g)
  let d1 := ((s (h + 1) 3).r 8).x (s (h + 1) 0); let b1 := ((s (h + 1) 1).r 7).x (s (h + 1) 2); let a1 := (d1.r 16).x (s h 3); let c1 := (b1.r 12).x (s h 1)
  [(s h 0, s h 1, t1), (t1, m 0, a1), (s h 2, d1, c1), (a1, b1, t2), (t2, m 1, s (h + 1) 0)].getD (j % 6) (c1, s (h + 1) 3, s (h + 1) 2)

variable {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
def bitF (R : Type) [Field R] (c : S × U) : Fm R S U := (0, fun p u => if c = (p, u) then 1 else 0)
theorem ev_bit {R} [Field R] [Algebra Z2 R] (B) (c : S × U) : ev B (bitF R c) = algebraMap Z2 R (B c.1 c.2) := by
  simp [ev, bitF, ← Fintype.sum_prod_type']
theorem fm_ok {B} {f : ℕ → ℕ → Fm Z2 S U} {z : ℕ → BlakeCompression.W} (h : ∀ n, ∀ u < 32, ev B (f n u) = zb ((z n).getLsbD u)) :
    ∀ e : Ex, ∀ u < 32, ev B (e.fm f u) = zb ((e.val z).getLsbD u)
  | .w n, u, l => h n u l
  | .x a b, u, l => by rw [Ex.fm, map_add, fm_ok h a u l, fm_ok h b u l, Ex.val, BitVec.getLsbD_xor, zb_xor]
  | .r a k, u, l => by
    rw [Ex.fm, fm_ok h a _ (by omega), Ex.val, BitVec.getLsbD_rotateLeft]
    by_cases c : u < k % 32 <;> simp only [c, l, decide_true, decide_false, Bool.cond_true, Bool.cond_false, Bool.true_and] <;> congr 2 <;> omega
  | .m a, u, l => by rw [Ex.fm, Ex.val, BitVec.getLsbD_and, Word.L_bit u l]; split <;> simp [*, fm_ok h a u l, show zb false = 0 from rfl, -BitVec.getLsbD_eq_getElem]
  | .s a, u, l => by
    rw [Ex.fm, Ex.val, BitVec.getLsbD_shiftLeft]; split <;> simp [*, fm_ok h a (u - 1) (by omega), show zb false = 0 from rfl, -BitVec.getLsbD_eq_getElem]
  | .o, u, _ => by simp [Ex.fm, Ex.val, zb]
/-- cell i n = where bit n of block i is committed; pos w = (block, place) of word w; idle slots and pads are free -/
structure Lay (P : Pg) (S U : Type) where
  (ai ab : List ℕ) (sl hw N : ℕ) (pt sp pub : ℕ → Q)
  hp : Set.InjOn pt (Set.Iic N)
  hs : Set.InjOn sp (Set.Iic 62)
  hN : ∀ a ∈ ai ++ ab, 2 * a ≤ N
  cell : ℕ → ℕ → S × U
  pos : ℕ → ℕ × ℕ
  h1 : sz ai = 336 + sl
  h2 : P.ca.size ≤ sz ab
  h3 : ((List.finRange P.ro.size).flatMap fun g => P.ro[g].1.map (·, g)).length ≤ sz ab * sl
  h4 : ∀ n < P.ca.size, ∀ g < 10, P.np ≤ cw P n g ∧ pos (cw P n g) = (n, g)
  h5 : 0 < P.np ∧ pub 0 = 1
  p0 : ℕ → Fm Q S U
  (idle p1 p2 : ℕ → ℕ → Fm Q S U)
variable {P : Pg} (L : Lay P S U)
namespace Lay
def cst (i k : ℕ) : BlakeCompression.W := (BlakeCompression.IV.take 4 ++ RowChecker.flat [(ctr P P.ca[i]!).1, (ctr P P.ca[i]!).2]).getD k 0
def wf (i n u : ℕ) : Fm Z2 S U := if n < 360 + 4 * L.hw then bitF Z2 (L.cell i (32 * n + u)) else (zb ((cst (P := P) i (n - (360 + 4 * L.hw))).getLsbD u), 0)
noncomputable def fo (f : ℕ) : Fm Q S U := (P.fo[f]!.map fun e : ℕ × ℕ × ℕ => P.co[e.2.2]! • if e.1 < P.np then ((view P e.2.1 (L.pub e.1), 0) : Fm Q S U) else
  ∑ b ∈ range 128, (P.vw[e.2.1]!)[b]! • bitF Q (L.cell (L.pos e.1).1 (128 * (L.pos e.1).2 + b))).sum
def pr (j i : ℕ) := ((List.finRange P.ro.size).flatMap fun g => P.ro[g].1.map (·, g))[i * L.sl + (j - 336)]?
def ad (j i : ℕ) (f : Ex × Ex × Ex → Ex) (u : ℕ) : Fm Z2 S U := if i < P.ca.size then (f (adE (40 + 4 * L.hw) (360 + 4 * L.hw) j)).fm (L.wf i) u else 0
noncomputable def kl : KL Q S U (Fin P.ro.size) (Fin 128) where
  ai := L.ai; ab := L.ab; ex := exn 3 L.ab; deg := 3 * sz L.ab + P.ro.size; N := L.N; pt := L.pt; sp := L.sp; hp := L.hp; hs := L.hs; hN := L.hN
  bX := _
  ind := indX
  kind j := if h : num _ j < 336 then some (⟨num _ j / 128, by omega⟩, ⟨num _ j % 128, by omega⟩) else none
  kinj j j' k a b := by
    split at a <;> split at b <;> cases a <;> simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq] at b
    exact num_inj _ (by omega)
  x j i u := if u.1 < 31 then L.ad (num _ j) (num _ i) (fun e => e.2.2.x e.2.1) u else 0
  y j i u := if u.1 < 31 then L.ad (num _ j) (num _ i) (fun e => e.2.2.x e.1) u else 0
  z j i u := let c := L.ad (num _ j) (num _ i) fun e => (e.1.x e.2.1).x e.2.2; (if u.1 < 31 then c u else 0) + c ((u + 1) % 32)
  row j i := (L.pr (num _ j) (num _ i)).map (·.2)
  A j i := (L.pr (num _ j) (num _ i)).elim (L.idle (num _ j) (num _ i)) fun p => L.fo p.1.1
  B j i := (L.pr (num _ j) (num _ i)).elim 0 fun p => L.fo p.1.2
  C g := L.fo P.ro[g].2
  γ g := 3 * sz L.ab + g
  i0 _ := org _
  j0 := org _
  inj := by
    rintro (⟨a, e⟩ | a) (⟨b, f⟩ | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, expo_num] at h
    · rw [num_inj _ (by omega : num _ a = num _ b), Fin.ext (by omega : e.1 = f.1)]
    · have := num_lt _ a; omega
    · have := num_lt _ b; omega
    · rw [Fin.ext (by omega : a.1 = b.1)]
  le := by
    rintro (⟨a, e⟩ | a) <;> simp only [Sum.elim_inl, Sum.elim_inr, expo_num]
    · have := num_lt _ a; omega
    · omega
  lr _ i _ _ := by have := num_lt _ i; rw [expo_num]; omega
  l0 _ := by rw [expo_num, num_org]; omega
  p0 := L.p0; p1 := L.p1; p2 := L.p2
variable (B : S → U → Z2)
def bt (i n : ℕ) : Bool := decide (B (L.cell i n).1 (L.cell i n).2 = 1)
noncomputable def W (w : ℕ) : Q := if w < P.np then L.pub w else bq fun b => L.bt B (L.pos w).1 (128 * (L.pos w).2 + b)
theorem fo_ok (f) : ev B (L.fo f) = fv P (L.W B) f := by
  rw [fo, fv, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp, map_smul, smul_eq_mul, W]
  split
  · simp [ev]
  · rw [map_sum, view, apl_sum]
    exact congrArg _ (sum_congr rfl fun b m => by rw [map_smul, ev_bit, bq_bit _ b (mem_range.1 m), bt, zb_dec]; rfl)
/-- **The program layer's relation gives Sat: the program's rows and true calls** -/
theorem sat (h : L.kl.Rel B) : Sat P (L.W B) RealLg := by
  refine ⟨(if_pos L.h5.1).trans L.h5.2, fun r m => ?_, fun x m => ?_⟩
  · obtain ⟨g, e, rfl⟩ := Array.getElem_of_mem m
    refine Eq.trans (congrArg₂ _ ?_ (L.fo_ok B _).symm) (h.2 ⟨g, e⟩)
    let ψ : (ℕ × ℕ) × Fin P.ro.size → Q := fun p => if p.2 = ⟨g, e⟩ then fv P (L.W B) p.1.1 * fv P (L.W B) p.1.2 else 0
    have k : ∀ (l : List _) n, l.length ≤ n → (l.map ψ).sum = ∑ u ∈ range n, l[u]?.elim 0 ψ := fun l n y => by
      rw [← sum_subset (range_subset_range.2 y) fun u _ z => by rw [List.getElem?_eq_none (by simpa using z)]; rfl, Finset.sum_range,
        ← Fin.sum_univ_fun_getElem]; simp
    refine Eq.trans ?_ ((k _ _ L.h3).trans ?_)
    · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← Fin.sum_univ_def,
        sum_eq_single ⟨g, e⟩ (fun b _ n => by simp [ψ, Function.comp_def, n]) (by simp)]
      simp [ψ, Function.comp_def]
    rw [sum_mul', ← sum_num]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine Eq.trans ?_ ((sum_num L.ai fun j => if j < 336 then 0 else (L.pr j (num _ i)).elim 0 ψ).symm.trans (sum_congr rfl fun j _ => ?_))
    · rw [L.h1, sum_range_add, sum_eq_zero (s := range 336) fun j y => if_pos (mem_range.1 y), zero_add]
      exact sum_congr rfl fun b _ => by rw [if_neg (by omega), pr, Nat.add_sub_cancel_left]
    · simp only [kl]
      split
      · simp
      · cases L.pr (num _ j) (num _ i) <;> simp [ψ, fo_ok]
  obtain ⟨i, e, rfl⟩ := Array.getElem_of_mem m
  rw [← getElem!_pos P.ca i e]
  let z : ℕ → BlakeCompression.W := fun n => if n < 360 + 4 * L.hw then bv 32 fun u => L.bt B i (32 * n + u) else cst (P := P) i (n - (360 + 4 * L.hw))
  have f := fm_ok (B := B) (f := L.wf i) (z := z) fun n u l => by
    simp only [wf, z]; split
    · rw [ev_bit, bv, (bv_ex ..).choose_spec u l, bt, zb_dec]; rfl
    · simp [ev]
  have a : ∀ j < 336, ∀ t, adE (40 + 4 * L.hw) (360 + 4 * L.hw) j = t → Ad (t.1.val z) (t.2.1.val z) (t.2.2.val z) := fun j y t w =>
    BitVec.eq_of_getLsbD_eq fun u l => by
      obtain ⟨j, rfl⟩ := num_sur L.ai j (by rw [L.h1]; omega)
      obtain ⟨c, q⟩ := num_sur L.ab i (e.trans_le L.h2)
      have := h.1 j c ⟨u, l⟩ (by simp [kl, y])
      simp only [kl, ad, q, e, w, ite_true, map_add, apply_ite (ev B), map_zero, f _ u l, f _ _ (Nat.mod_lt (u + 1) (by omega)), Ex.val] at this
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight]
      simp only [BitVec.getLsbD_and, Word.L_bit u l]
      by_cases c : u < 31
      · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm] at this
        simp only [c, ite_true, decide_true, Bool.and_true, Bool.cond_true] at this ⊢
        exact (by decide : ∀ p q r s, zb p * zb q + (zb r + zb s) = 0 → (p && q) = (r ^^ s)) _ _ _ _ this
      · obtain rfl : u = 31 := by omega
        simpa [zb] using this
  refine blake3_gates (z := z) (TR := 40 + 4 * L.hw) (NU := 360 + 4 * L.hw) (x := fun g => L.W B (cw P i g)) (fun h p g q => ?_) (fun g p k q => ?_) ?_
  · have b := fun k (r : k < 6) => a (24 * h + 6 * g + k) (by omega) _ (by
      simp only [adE, show (24 * h + 6 * g + k) / 24 = h by omega, show (24 * h + 6 * g + k) % 24 / 6 = g by omega,
        show (24 * h + 6 * g + k) % 6 = k by omega]; rfl)
    exact ⟨_, _, b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), b 4 (by omega), b 5 (by omega)⟩
  · refine BitVec.eq_of_getLsbD_eq fun u l => ?_
    simp only [z, W, (L.h4 i e g p).2]
    rw [if_pos (by omega), if_neg (L.h4 i e g p).1.not_gt, BitVec.getLsbD_extractLsb', hf_bit (by omega), bv, (bv_ex ..).choose_spec u l,
      bq_bit _ _ (by omega), decide_eq_true l, Bool.true_and]
    congr 1; omega
  · simp only [z, Nat.not_lt.2 (Nat.le_add_right ..), ite_false, Nat.add_sub_cancel_left]; rfl
end Lay
end NodeLayerPrograms
#print axioms NodeLayerPrograms.Lay.sat
