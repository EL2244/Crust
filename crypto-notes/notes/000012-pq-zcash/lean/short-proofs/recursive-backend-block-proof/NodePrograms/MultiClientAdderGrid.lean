import NodePrograms.SingleClientGrid
import ThreeOperandAdderLayer
/-! The program layer with three-operand adders, several copies of one program (clients) and the parity constraints of Lemma 10(b). Its relation K3.Rel gives each copy's constraints and true BLAKE3 calls. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace NodeLayerPrograms
open SampledLists SampledLists.TerminalLayers SampledLists.BuiltInstances Finset
open Leaf hiding ev
open TowerProofs (Q)
theorem sz_pos (l) : 0 < sz l := (num_org l).symm ▸ num_lt l (org l)
theorem sz_app (c) : ∀ l, sz (l ++ c) = sz l * sz c
  | [] => (one_mul _).symm
  | a :: l => by rw [List.cons_append, sz, sz, sz_app c l]; ring
def exc (dg : ℕ) (c : List ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], d => exn dg c d
  | s, _ :: _, 0 => s
  | s, a :: l, d + 1 => exc dg c (s * (a + 1)) l d
theorem expo_exc (dg c) : ∀ l s i, expo (l ++ c) (exc dg c s l) i = s * (num _ i % sz l) + dg * (num _ i / sz l)
  | [], s, i => by
    rw [show exc dg c s [] = exn dg c from funext fun _ => by rw [exc]]; exact (expo_num c dg i).trans (by simp [sz, Nat.mod_one])
  | a :: l, s, (i : Grid (a :: (l ++ c))) => by
    have d := dm (j := num _ i.2) (mem_range.2 i.1.2)
    change expo (a :: (l ++ c)) _ i = s * (num (a :: (l ++ c)) i % _) + dg * (num (a :: (l ++ c)) i / _)
    simp only [expo, exc, expo_exc dg c l]
    rw [num, sz, mul_comm (sz l), Nat.mod_mul, ← Nat.div_div_eq_div_mul, d.1, d.2]; ring
/-- operands x y z s u v w of pair k of G number g of half-round h -/
def sev (TR NU h g k t : ℕ) : Ex := let s := fun h' k => Ex.w (sti TR NU h' ((GI.getD (h % 2 * 4 + g) []).getD k 0))
  let m := fun e => Ex.w (8 + (SCH.getD (h / 2) []).getD (h % 2 * 8 + 2 * g + e) 0)
  let d1 := ((s (h + 1) 3).r 8).x (s (h + 1) 0); let b1 := ((s (h + 1) 1).r 7).x (s (h + 1) 2); let a1 := (d1.r 16).x (s h 3); let c1 := (b1.r 12).x (s h 1)
  [s h 0, s h 1, m 0, a1, s h 2, d1, c1, a1, b1, m 1, s (h + 1) 0, c1, s (h + 1) 3, s (h + 1) 2].getD (7 * k + t) .o
/-- (a, b, c, d) of places p, 112 + p, 224 + p, 336 + p -/
def ad3E (TR NU p : ℕ) : List Ex := let y := sev TR NU (p / 8) (p % 8 / 2) (p % 2); let e := (((y 0).x (y 1)).x (y 2)).x (y 3); let c := ((y 4).x (y 5)).x (y 6)
  [((y 0).x (y 2)).m.s.m, ((y 1).x (y 2)).m.s.m, .o, e, ((y 2).s.x (y 3)).m, e, (((y 2).s.x (y 2)).x e).m.x (e.r 31), .o,
   ((y 0).x (y 2)).m, ((y 1).x (y 2)).m, .o, .o, ((y 6).x (y 5)).m, ((y 6).x (y 4)).m, c.m.x (c.r 31)]
variable {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
/-- cell y i n = where bit n of block i of client y is committed; pos w = (block, place) of word w; idle slots and pads are free -/
structure Lay3 (P : Pg) (S U : Type) where
  (ai ab cl : List ℕ) (sl hw N nl : ℕ) (pt sp pub par : ℕ → Q)
  hp : Set.InjOn pt (Set.Iic N)
  hs : Set.InjOn sp (Set.Iic 93)
  hN : ∀ a ∈ ai ++ (ab ++ cl), 3 * a ≤ N
  cell : ℕ → ℕ → ℕ → S × U
  pos : ℕ → ℕ × ℕ
  h1 : sz ai = 448 + sl
  h2 : P.ca.size ≤ sz ab
  h3 : ((List.finRange P.ro.size).flatMap fun g => P.ro[g].1.map (·, g)).length ≤ sz ab * sl
  h4 : ∀ n < P.ca.size, ∀ g < 10, P.np ≤ cw P n g ∧ pos (cw P n g) = (n, g)
  h5 : 0 < P.np ∧ pub 0 = 1
  p0 : ℕ → Fm Q S U
  (idle idd p1 p2 : ℕ → ℕ → Fm Q S U)
variable {P : Pg} (L : Lay3 P S U)
namespace Lay3
def wf (y i n u : ℕ) : Fm Z2 S U := if n < 248 + 4 * L.hw then bitF Z2 (L.cell y i (32 * n + u)) else (zb ((Lay.cst (P := P) i (n - (248 + 4 * L.hw))).getLsbD u), 0)
noncomputable def vf (y : ℕ) (m : ℕ → Q) (w : ℕ) : Fm Q S U := if w < P.np then (Q.apl m (L.pub w) 128, 0) else
  ∑ b ∈ range 128, m b • bitF Q (L.cell y (L.pos w).1 (128 * (L.pos w).2 + b))
noncomputable def fo (y f : ℕ) : Fm Q S U := (P.fo[f]!.map fun e : ℕ × ℕ × ℕ => P.co[e.2.2]! • L.vf y (fun b => (P.vw[e.2.1]!)[b]!) e.1).sum
def pr (j i : ℕ) := ((List.finRange P.ro.size).flatMap fun g => P.ro[g].1.map (·, g))[i * L.sl + (j - 448)]?
abbrev bk (i : Grid (L.ab ++ L.cl)) := num _ i % sz L.ab
def cy (i : Grid (L.ab ++ L.cl)) : Fin (sz L.cl) := ⟨num _ i / sz L.ab, Nat.div_lt_of_lt_mul (by rw [← sz_app]; exact num_lt _ i)⟩
def ad (j : Grid L.ai) (i : Grid (L.ab ++ L.cl)) (t : ℕ) (u : Fin 32) : Fm Z2 S U :=
  if L.bk i < P.ca.size then ((ad3E (40 + 4 * L.hw) (248 + 4 * L.hw) (num _ j % 112)).getD (4 * (num _ j / 112) + t) .o).fm (L.wf (L.cy i) (L.bk i)) u else 0
theorem fst (y : Fin (sz L.cl)) : ∃ c, num (L.ab ++ L.cl) c = sz L.ab * y := num_sur _ _ (by rw [sz_app]; exact Nat.mul_lt_mul_of_pos_left y.2 (sz_pos _))
theorem sep {d a b y z : ℕ} (ha : a < d) (hb : b < d) (e : a + d * y = b + d * z) : a = b ∧ y = z := by
  have := congrArg (· % d) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact ⟨this, Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)⟩
theorem top {d a y k : ℕ} (ha : a < d) (hy : y < k) : a + d * y < d * k := by nlinarith
noncomputable def kl : K3 Q S U (Fin (sz L.cl) × Fin P.ro.size ⊕ Fin L.nl) (Fin 128) where
  ai := L.ai; ab := L.ab ++ L.cl; ex := exc (3 * sz L.ab + P.ro.size) L.cl 3 L.ab; deg := (3 * sz L.ab + P.ro.size) * sz L.cl + L.nl
  N := L.N; pt := L.pt; sp := L.sp; hp := L.hp; hs := L.hs; hN := L.hN
  bX := _
  ind := indX
  kind j := if h : num _ j < 448 then some (⟨num _ j / 336, by omega⟩, ⟨num _ j % 112, by omega⟩) else none
  x j i := L.ad j i 0
  y j i := L.ad j i 1
  z j i := L.ad j i 2
  d j i := L.ad j i 3
  row j i := (L.pr (num _ j) (L.bk i)).map fun p => .inl (L.cy i, p.2)
  A j i := (L.pr (num _ j) (L.bk i)).elim (L.idle (num _ j) (num _ i)) fun p => L.fo (L.cy i) p.1.1
  B j i := (L.pr (num _ j) (L.bk i)).elim 0 fun p => L.fo (L.cy i) p.1.2
  D j i := (L.pr (num _ j) (L.bk i)).elim (L.idd (num _ j) (num _ i)) fun _ => 0
  C := Sum.elim (fun g => L.fo g.1 P.ro[g.2].2) fun j => (L.par j, 0) + ∑ y ∈ range (sz L.cl), L.vf y (fun b => Q.of (2 ^ b)) (j + 1)
  γ := Sum.elim (fun g => 3 * sz L.ab + g.2 + (3 * sz L.ab + P.ro.size) * g.1) fun j => (3 * sz L.ab + P.ro.size) * sz L.cl + j
  i0 := Sum.elim (fun g => (L.fst g.1).choose) fun _ => org _
  j0 := org _
  inj := by
    have p := fun i => Nat.mod_lt (num (L.ab ++ L.cl) i) (sz_pos L.ab)
    have t := fun i (e : Fin 3) => show 3 * (num _ i % sz L.ab) + e < 3 * sz L.ab + P.ro.size by have := p i; omega
    have t' := fun (g : Fin P.ro.size) => show 3 * sz L.ab + g < 3 * sz L.ab + P.ro.size by omega
    rintro (⟨a, e⟩ | a | a) (⟨b, f⟩ | b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, expo_exc, Nat.add_right_comm (3 * _) (_ * _)] at h
    · have := sep (t a e) (t b f) h
      rw [num_inj _ (by rw [← Nat.mod_add_div (num _ a) (sz L.ab), this.2, show num _ a % sz L.ab = num _ b % sz L.ab by omega, Nat.mod_add_div] : num _ a = num _ b),
        Fin.ext (by omega : e.1 = f.1)]
    · have := sep (t a e) (t' _) h; have := p a; omega
    · have := top (t a e) (L.cy a).2; simp only [cy] at this; omega
    · have := sep (t' _) (t b f) h; have := p b; omega
    · have := sep (t' _) (t' _) h; rw [Prod.ext (Fin.ext this.2) (Fin.ext (by omega : a.2.1 = b.2.1))]
    · have := top (t' a.2) a.1.2; omega
    · have := top (t b f) (L.cy b).2; simp only [cy] at this; omega
    · have := top (t' b.2) b.1.2; omega
    · rw [Fin.ext (by omega : a.1 = b.1)]
  le := by
    rintro (⟨a, e⟩ | a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr, expo_exc]
    · have := top (show 3 * (num _ a % sz L.ab) + e < 3 * sz L.ab + P.ro.size by have := Nat.mod_lt (num _ a) (sz_pos L.ab); omega) (L.cy a).2
      simp only [cy] at this; omega
    · have := top (show 3 * sz L.ab + a.2 < 3 * sz L.ab + P.ro.size by omega) a.1.2; omega
    · omega
  lr _ i _ e := by
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
    have := Nat.mod_lt (num _ i) (sz_pos L.ab); simp only [expo_exc, Sum.elim_inl, cy]; omega
  l0 := by
    rintro (g | g) <;> simp only [expo_exc, Sum.elim_inl, Sum.elim_inr, num_org]
    · rw [(L.fst g.1).choose_spec, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (sz_pos _)]; omega
    · simp
  p0 := L.p0; p1 := L.p1; p2 := L.p2
variable (B : S → U → Z2) (y : ℕ)
def bt (i n : ℕ) : Bool := decide (B (L.cell y i n).1 (L.cell y i n).2 = 1)
noncomputable def W (w : ℕ) : Q := if w < P.np then L.pub w else bq fun b => L.bt B y (L.pos w).1 (128 * (L.pos w).2 + b)
theorem vf_ok (m w) : ev B (L.vf y m w) = Q.apl m (L.W B y w) 128 := by
  unfold vf W; split
  · simp [ev]
  · rw [map_sum, apl_sum]
    exact sum_congr rfl fun b m => by rw [map_smul, ev_bit, bq_bit _ b (mem_range.1 m), bt, zb_dec]; rfl
theorem fo_ok (f) : ev B (L.fo y f) = fv P (L.W B y) f := by
  rw [fo, fv, map_list_sum, List.map_map]
  exact congrArg _ (List.map_congr_left fun e _ => by simp only [Function.comp, map_smul, smul_eq_mul, vf_ok]; rfl)
/-- parity rows -/
theorem parity (h : L.kl.Rel B) (j : Fin L.nl) : L.par j + ∑ y ∈ range (sz L.cl), L.W B y (j + 1) = 0 := by
  have := h.2 (.inr j)
  rw [sum_eq_zero fun i _ => sum_eq_zero fun c m => absurd (mem_filter.1 m).2.2 (by simp [kl]), zero_add] at this
  simp only [kl, Sum.elim_inr, map_add, map_sum, vf_ok, Q.apl_id] at this
  simpa [ev] using this
/-- **With three-operand adders, the program layer's relation gives Sat for each client** -/
theorem sat (h : L.kl.Rel B) (hy : y < sz L.cl) : Sat P (L.W B y) RealLg := by
  refine ⟨(if_pos L.h5.1).trans L.h5.2, fun r m => ?_, fun x m => ?_⟩
  · obtain ⟨g, e, rfl⟩ := Array.getElem_of_mem m
    refine Eq.trans (congrArg₂ _ ?_ (L.fo_ok B y _).symm) (h.2 (.inl (⟨y, hy⟩, ⟨g, e⟩)))
    let ψ : (ℕ × ℕ) × Fin P.ro.size → Q := fun p => if p.2 = ⟨g, e⟩ then fv P (L.W B y) p.1.1 * fv P (L.W B y) p.1.2 else 0
    have k : ∀ (l : List _) n, l.length ≤ n → (l.map ψ).sum = ∑ u ∈ range n, l[u]?.elim 0 ψ := fun l n y => by
      rw [← sum_subset (range_subset_range.2 y) fun u _ z => by rw [List.getElem?_eq_none (by simpa using z)]; rfl, Finset.sum_range,
        ← Fin.sum_univ_fun_getElem]; simp
    refine Eq.trans ?_ ((k _ _ L.h3).trans ?_)
    · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← Fin.sum_univ_def,
        sum_eq_single ⟨g, e⟩ (fun b _ n => by simp [ψ, Function.comp_def, n]) (by simp)]
      simp [ψ, Function.comp_def]
    have p := sz_pos L.ab
    refine Eq.trans ?_ ((sum_num (L.ab ++ L.cl) fun n => if n / sz L.ab = y then ∑ j, if num L.ai j < 448 then 0 else (L.pr (num _ j) (n % sz L.ab)).elim 0 ψ else 0).symm.trans
      (sum_congr rfl fun i _ => ?_))
    · rw [sum_mul', sz_app, mul_comm, sum_mul', sum_eq_single y (fun b _ n => sum_eq_zero fun c m => if_neg (by rwa [(dm m).1])) (by simp [hy])]
      refine sum_congr rfl fun i m => ?_
      rw [(dm m).1, (dm m).2, if_pos rfl, sum_num L.ai fun j => if j < 448 then 0 else (L.pr j i).elim 0 ψ, L.h1, sum_range_add,
        sum_eq_zero (s := range 448) fun j y => if_pos (mem_range.1 y), zero_add]
      exact sum_congr rfl fun b _ => by rw [if_neg (by omega), pr, Nat.add_sub_cancel_left]
    · rw [sum_filter]
      split
      · next w =>
        refine sum_congr rfl fun j _ => ?_
        simp only [kl, cy, w]
        split
        · simp
        · cases L.pr (num _ j) (L.bk i) <;> simp [ψ, fo_ok]
      · next w => exact (sum_eq_zero fun j _ => if_neg (by simp [kl, cy, w])).symm
  obtain ⟨i, e, rfl⟩ := Array.getElem_of_mem m
  rw [← getElem!_pos P.ca i e]
  let z : ℕ → BlakeCompression.W := fun n => if n < 248 + 4 * L.hw then bv 32 fun u => L.bt B y i (32 * n + u) else Lay.cst (P := P) i (n - (248 + 4 * L.hw))
  have f := fm_ok (B := B) (f := L.wf y i) (z := z) fun n u l => by
    simp only [wf, z]; split
    · rw [ev_bit, bv, (bv_ex ..).choose_spec u l, bt, zb_dec]; rfl
    · simp [ev]
  obtain ⟨c, q⟩ := num_sur (L.ab ++ L.cl) (i + sz L.ab * y) (by rw [sz_app]; exact top (e.trans_le L.h2) hy)
  have q1 : L.bk c = i := by rw [bk, q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e.trans_le L.h2)]
  have q2 : (L.cy c).1 = y := by rw [cy, Fin.val_mk, q, Nat.add_mul_div_left _ _ (sz_pos _), Nat.div_eq_of_lt (e.trans_le L.h2), zero_add]
  have a : ∀ g < 112, ∀ u < 32, ∀ b : ℕ → Bool, (∀ t, (((ad3E (40 + 4 * L.hw) (248 + 4 * L.hw) g).getD t .o).val z).getLsbD u = b t) →
      (b 0 && b 1 && !b 3 ^^ b 2 ^^ (b 4 && b 5 && !b 7 ^^ b 6) ^^ (b 8 && b 9 && !b 11 ^^ b 10)) = false ∧ (b 12 && b 13 && !b 15 ^^ b 14) = false := fun g p u l b w => by
    classical
    choose J hJ using fun t : Fin 4 => num_sur L.ai (112 * t + g) (by rw [L.h1]; omega)
    have v : ∀ t s, ev B (L.ad (J t) c s ⟨u, l⟩) = zb (b (4 * t + s)) := fun t s => by
      rw [ad, q1, q2, if_pos e, f _ u l, hJ, show (112 * t.1 + g) % 112 = g by omega, show (112 * t.1 + g) / 112 = t by omega, w]
    have n : J.Injective := fun s t x => by have := hJ s; rw [x, hJ] at this; omega
    have k := fun (r : Fin 3) (T : Finset (Fin 4)) (x : ∀ t, t ∈ T ↔ t.1 / 3 = r) => ((sum_image (s := T) n.injOn).symm.trans (sum_congr (Finset.ext fun j => by
      refine mem_image.trans (Iff.trans ?_ (show L.kl.kind j = some (r, ⟨g, p.trans (by decide)⟩) ↔ _ from ⟨fun o => (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, o⟩, UniformProbability.mf⟩))
      simp only [kl, x]
      refine ⟨by rintro ⟨t, o, rfl⟩; rw [dif_pos (by rw [hJ]; omega)]; simp only [hJ, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]; omega, fun o => ?_⟩
      split at o <;> simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] at o
      exact ⟨⟨num _ j / 112, by omega⟩, by dsimp only; omega, num_inj _ (by rw [hJ]; dsimp only; omega)⟩) fun _ _ => rfl)).trans (h.1 ⟨u, l⟩ c (r, ⟨g, p.trans (by decide)⟩))
    have k0 := k 0 {0, 1, 2} (by decide)
    have k1 := k 1 {3} (by decide)
    have o : ∀ p q r s, zb p * zb q * (1 + zb r) + zb s = zb (p && q && !r ^^ s) := by decide
    rw [sum_insert (by decide), sum_pair (by decide)] at k0
    simp only [kl, v, o, sum_singleton, ← zb_xor, ← Bool.xor_assoc] at k0 k1
    have : ∀ p, zb p = 0 → p = false := by decide
    exact ⟨by rw [← this _ k0]; simp only [Bool.xor_assoc]; rfl, this _ k1⟩
  refine blake3_gates (z := z) (TR := 40 + 4 * L.hw) (NU := 248 + 4 * L.hw) (x := fun g => L.W B y (cw P i g)) (fun h p g q => ?_) (fun g p k q => ?_) ?_
  · have b : ∀ k < 2, ∀ t, t = sev (40 + 4 * L.hw) (248 + 4 * L.hw) h g k → (t 3).val z = (t 0).val z + (t 1).val z + (t 2).val z ∧
        Ad ((t 4).val z) ((t 5).val z) ((t 6).val z) := fun k r t w => by
      have a := fun u l => a (8 * h + 2 * g + k) (by omega) u l _ fun _ => rfl
      simp only [ad3E, show (8 * h + 2 * g + k) / 8 = h by omega, show (8 * h + 2 * g + k) % 8 / 2 = g by omega, show (8 * h + 2 * g + k) % 2 = k by omega, ← w,
        List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Ex.val, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.xor_false, Bool.not_false, Bool.and_true] at a
      refine ⟨ad3 fun u l => (a u l).1, BitVec.eq_of_getLsbD_eq fun u l => ?_⟩
      have := (by decide : ∀ p q : Bool, (p ^^ q) = false → p = q) _ _ (a u l).2
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft] at this
      rwa [BitVec.getLsbD_and, BitVec.getLsbD_xor (x := _ &&& _), BitVec.getLsbD_rotateRight]
    have b0 := b 0 (by omega) _ rfl
    have b1 := b 1 (by omega) _ rfl
    exact ⟨_, _, (Word.add_iff ..).2 rfl, (Word.add_iff ..).2 b0.1, b0.2, (Word.add_iff ..).2 rfl, (Word.add_iff ..).2 b1.1, b1.2⟩
  · refine BitVec.eq_of_getLsbD_eq fun u l => ?_
    simp only [z, W, (L.h4 i e g p).2]
    rw [if_pos (by omega), if_neg (L.h4 i e g p).1.not_gt, BitVec.getLsbD_extractLsb', hf_bit (by omega), bv, (bv_ex ..).choose_spec u l,
      bq_bit _ _ (by omega), decide_eq_true l, Bool.true_and]
    congr 1; omega
  · simp only [z, Nat.not_lt.2 (Nat.le_add_right ..), ite_false, Nat.add_sub_cancel_left]; rfl
end Lay3
end NodeLayerPrograms
#print axioms NodeLayerPrograms.Lay3.sat
#print axioms NodeLayerPrograms.Lay3.parity
