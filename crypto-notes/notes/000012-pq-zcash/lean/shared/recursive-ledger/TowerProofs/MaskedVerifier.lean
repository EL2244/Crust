import TowerProofs.MaskedFormat
import TowerProofs.MaskedVerifierEvaluators
/-! The labelled masked verifier VMX at the concrete format, with its weights; safeMX. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps
section
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
def wKm (g C H ub : ℕ) (c rp : List K) (j : ℕ) (p : List K) : K := ee j rp.reverse ((p.drop 9).take g) * ee j (c.take 9).reverse (ic p) *
  ∑ u ∈ range (2 ^ (ub + 1)), et (c.drop 9) u ^ 2 ^ j * (unit C H 0 (4 * C) u).elim 0 fun U => eqT (p.drop (9 + g)) (U + 4)
theorem wKm_ext {g C H ub nJ} (sh : ∀ a al U, blk g a al U + 2048 = blk g a al (U + 4)) {c rp : List K} (j) (hc : c.length = 10 + ub) (hr : rp.length = g) (n : 9 + g ≤ nJ) : Ext nJ (wKm g C H ub c rp j) fun J =>
    push (range (2 ^ (10 + ub)) ×ˢ range (2 ^ g)) (fun y => eqT c y.1 * eqT rp y.2) (fun y => (plK g C H ub y.2 y.1).map (· + 2048)) J ^ 2 ^ j := fun p l => by
  rw [← push_ext _ _ _ _ _ p l, wKm, ← ee_sum j hr (by simp; omega), ← ee_sum j (n := 9) (by simp; omega) rfl, ← sum_et rp hr fun x i => x ^ 2 ^ j * eqT _ i,
    ← sum_et (c.take 9) (by simp; omega) fun x i => x ^ 2 ^ j * eqT _ i, ← sum_et (c.drop 9) (by simp; omega) fun x i => x ^ 2 ^ j * (unit C H 0 (4 * C) i).elim 0 _]
  have := sum_app (c.take 9) (c.drop 9) (m := 9) (n := ub + 1) (by simp; omega) fun x i => ∑ k ∈ range (2 ^ g), (x * eqT rp k) ^ 2 ^ j * rd1 nJ (eqT p) ((plK g C H ub k i).map (· + 2048))
  rw [List.take_append_drop, show 9 + (ub + 1) = 10 + ub by omega] at this
  simp only [sum_product, this, mul_sum, sum_mul]
  refine sum_congr rfl fun y m => sum_congr rfl fun x k => sum_congr rfl fun a _ => ?_
  rw [rd1_eq l, plK, pow_add 2 9, ← Nat.div_div_eq_div_mul, show 512 = 2 ^ 9 by norm_num, (dm (mem_range.mp k) y).1, (dm (mem_range.mp k) y).2, ← brev_top _ _ (mem_range.mp m)]
  cases unit C H 0 (4 * C) (brev (ub + 1) y) with
  | none => simp
  | some U => simp only [Option.map_some, Option.elim_some]; rw [sh, blk_eq _ _ (by omega) (brev_lt 9 _) (brev_lt _ _)]; ring
def wEm (g neu : ℕ) (re b : List K) (j : ℕ) (p : List K) : K := ee j (re.drop (re.length - g)).reverse ((p.drop 9).take g) *
  (∑ s ∈ range (2 ^ b.length), et b s ^ 2 ^ j * eqT ((p.drop (9 + g)).take 2) s) * ∑ u ∈ range neu, et (re.take (re.length - g)) u ^ 2 ^ j * eqT (p.drop (11 + g)) (u + 1)
theorem wEm_eq {g neu} (sh : ∀ a al U, blk g a al U + 2048 = blk g a al (U + 4)) {re b p : List K} (j) {a} (ha : a < 512) (hg : g ≤ re.length) (hn : neu ≤ 2 ^ (re.length - g)) (hb : b.length ≤ 2) (l : 11 + g ≤ p.length) :
    ∑ s ∈ range (2 ^ b.length), ∑ E ∈ range (2 ^ re.length), (eqT b s * et re E) ^ 2 ^ j *
      ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).map (· + 2048)).elim 0 (eqT p) = eqT (ic p) a * wEm g neu re b j p := by
  have := fun F => sum_app (re.drop (re.length - g)).reverse (re.take (re.length - g)).reverse (m := g) (n := re.length - g) (by simp; omega) F
  rw [← List.reverse_append, List.take_append_drop, Nat.add_sub_cancel' hg] at this
  rw [wEm, ← ee_sum j (n := g) (by simp; omega) (by simp; omega), ← sum_et b rfl fun x i => x ^ 2 ^ j * eqT _ i]
  simp only [mul_sum, sum_mul]; rw [sum_comm (s := range neu)]
  refine sum_congr rfl fun s _ => (this fun x E => (eqT b s * x) ^ 2 ^ j * ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).map (· + 2048)).elim 0 (eqT p)).trans ?_
  rw [← sum_subset (range_mono hn) fun u _ m => sum_eq_zero fun x k => by rw [(dm (mem_range.mp k) u).2, if_neg (mt mem_range.mpr m)]; simp]
  refine sum_congr rfl fun u m => sum_congr rfl fun x k => ?_
  have e := eqT_add ((p.drop (9 + g)).take 2) ((p.drop (9 + g)).drop 2) (n := 2) (by simp; omega) ((brev_lt b.length s).trans_le (Nat.pow_le_pow_right two_pos hb)) (u + 1)
  rw [List.take_append_drop, List.drop_drop, show 9 + g + 2 = 11 + g by omega] at e
  rw [(dm (mem_range.mp k) u).1, (dm (mem_range.mp k) u).2, if_pos (mem_range.mp m), Option.map_some, Option.elim_some, sh, blk_eq _ _ (by omega) ha (mem_range.mp k), show 4 * u + brev b.length s + 4 = brev b.length s + 2 ^ 2 * (u + 1) by ring, e]
  simp only [et]; ring
def wPm (g neu nt : ℕ) (r b : List K) (j : ℕ) (p : List K) : K := ee j (r.drop (3 + nt) ++ r.take 3).reverse (ic p) * wEm g neu ((r.drop 3).take nt) b j p
theorem wPm_ext {g ne neu nt nJ l} (sh : ∀ a al U, blk g a al U + 2048 = blk g a al (U + 4)) {r b : List K} (j) (hr : r.length = 9 + nt) (hb : b.length = ns l) (h : 4 ≤ ne ∧ nt ≤ ne ∧ g ≤ nt ∧ neu ≤ 2 ^ (nt - g) ∧ 11 + g ≤ nJ) :
    Ext nJ (wPm g neu nt r b j) fun J => push (range (2 ^ ns l) ×ˢ range (2 ^ (9 + nt))) (fun x => eqT b x.1 * eqT r x.2)
      (fun x => (plL g ne neu l (fiP ne (9 + nt) x.2).1 (fiP ne (9 + nt) x.2).2.1 (fiP ne (9 + nt) x.2).2.2 x.1).map (· + 2048)) J ^ 2 ^ j := fun p e => by
  obtain ⟨k, rfl⟩ : ∃ k, ne = k + 4 := ⟨ne - 4, by omega⟩
  have lr : ((r.drop 3).take nt).length = nt := by simp; omega
  rw [← push_ext _ _ _ _ _ p e, wPm, ← ee_sum j (n := 9) (by simp; omega) rfl]
  simp only [sum_product, plL, fiP, Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.mod_add_div, rd1_eq e, show 9 + nt - 6 = 3 + nt by omega,
    eN_inv ((brev_lt nt _).trans_le (Nat.pow_le_pow_right two_pos h.2.1))]
  rw [sum_congr rfl fun s _ => sum_fi hr fun v a E => (eqT b s * v) ^ 2 ^ j * ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev (ns l) s)) else none).map (· + 2048)).elim 0 (eqT p), sum_comm, sum_mul]
  refine sum_congr rfl fun a m => ?_
  have w := wEm_eq (g := g) (neu := neu) sh (re := (r.drop 3).take nt) (b := b) (p := p) j (mem_range.mp m) (by omega) (lr.symm ▸ h.2.2.2.1) (hb ▸ ns_le l) (by omega)
  rw [lr, hb] at w
  rw [mul_assoc, ← w]; simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
/-- the weight of the mask block U -/
def w1s (U : ℕ) (c : List K) (j : ℕ) (p : List K) : K := ee j ((c.drop 2).take 7).reverse (ic p) * ((c.getD 0 0 * c.getD 1 0) ^ 2 ^ j * (eqT (p.drop 9) U * (ic p).getD 7 0 * (ic p).getD 8 0))
theorem w1_ext {U nJ} {c : List Q} (j) (h : 9 ≤ c.length) (n : 9 ≤ nJ) : Ext nJ (w1s U c j) fun J => push (range 128) (fun a => et (c.take 9) (384 + a)) (fun a => some (blk 0 (384 + a) 0 U)) J ^ 2 ^ j := fun p l => by
  have t := (ReferenceVerifier.WeightExact.ee_take j ((c.drop 2).take 7).reverse (ic p) (n := 7) (by simp)).symm
  rw [← push_ext _ _ _ _ _ p l, w1s, t, ← ee_sum j (n := 7) (by simp; omega) rfl, sum_mul, show 128 = 2 ^ 7 from rfl]
  refine sum_congr rfl fun a m => ?_
  have m : a < 2 ^ 7 := mem_range.mp m
  have e1 := et_blk (r := c.take 9) (s := 7) (by simp; omega) a 3 m
  have e2 := eqT_add ((ic p).take 7) ((ic p).drop 7) (n := 7) rfl m 3
  rw [show (c.take 9).length - 7 = 2 by simp; omega, List.take_take, List.drop_take] at e1; rw [List.take_append_drop] at e2
  rw [rd1_eq l, Option.elim_some, blk_eq _ _ (by omega) (by omega) (by norm_num), show 384 + a = a + 2 ^ 7 * 3 by omega, e1, e2, show eqT ((ic p).drop 7) 3 = (ic p).getD 7 0 * (ic p).getD 8 0 by simp [eqT, ic, pick],
    show et (c.take (min 2 9)) 3 = c.getD 0 0 * c.getD 1 0 by
      obtain _ | ⟨x, _ | ⟨y, c⟩⟩ := c <;> simp at h
      simp [et, eqT, mul_comm], show eqT ((p.drop 9).take 0) 0 = 1 by simp [eqT], mul_pow]; ring
end
namespace ReferenceVerifier
open WeightExact Fmt
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q) (un : Msg → Msg → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q) (D : Pads)
noncomputable def plM : PlE Q := { plE (kl f) P f.NT with w := fun _ => wPm f.gg f.C f.NT }
noncomputable def slotM (S : List Q) : SlotE Q := { slotE f (kl f) P TB S with w := wKm f.gg f.C f.H (lg f.nu) }
/-- the verifier of V: key (37 words), three constant words, then Mk.VX with columns decoded by the key; the output keeps the key -/
noncomputable def VMX (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) : IOP Msg Cell Msg (Msg × Msg × List (List Q) × (ℕ → Q)) := .send 74 fun ky => .send 6 fun _ =>
  ((mkV c f P TB D).VX dK (c.src f.X) f.X IndexMaps.ns (plM f P) (w1s (f.nU - 1)) (D.gb + f.X + 64) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ (fun x => slotM f P TB (words dK f x))
    (lvM c (un ky) f q p) (c.lvU v (u.lk + lg u.nco) fun m => decQ f 1 v.R (dK m)) (lvs c dK f 2 r s)).bind fun o => .ret (ky, o)
structure GoodX : Prop where
  fit : Fits f (kl f) P
  up : ∀ s < 13, 2 ^ s ∣ KL.up P s
  run : ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, lg q.2.2 ≤ f.sp ∧ 2 ^ lg q.2.2 ∣ q.2.1 ∧ q.2.1 + 2 ^ lg q.2.2 ≤ 2 ^ f.sp
  nt : f.NT ≤ f.NE
  len : ∀ x ∈ P.clm, ∀ i < 8, ∀ l, x.2.2[go i]? = some (some l) → l.length ≤ 2 ^ f.gb (go i)
variable {c f P TB D}
theorem safeMX {q u r p v s} (h : GoodM f P TB D q u r p v s) (g : GoodX f P) (m : 4096 ≤ c.n) {tv} (t : Tabs f P TB tv) : IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T o =>
    let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c (un o.1) f q p) []
    (T[1]?.bind fun t => t 0) = some o.2.1 ∧ P.Rows tv (pubV f (words dK f o.2.1) 0)
      ((kl f).cl (shW (f.LN + 10) (N.bits (lo (ext T o.2.2.2 ((lvs c dK f 1 (u :: r) (v :: s)).map (·.toLv)) N.L0 0 2 o.2.2.1)))) 0)) (VMX c dK un f P TB D q u r p v s) [] := fun ky _ => by
  have n := h.num; have l := h.lv; have z := g.fit.n; have nt := g.nt; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  dsimp only [kl] at z
  have sh : ∀ a al U, blk f.gg a al U + 2048 = blk f.gg a al (U + 4) := fun a al U => by rw [n.1]; unfold blk; omega
  have o := lvs_ok dK m 1 (u :: r) (v :: s) (lvM c (un ky) f q p).toLv (by show Up f p.k (8 + 2 + (p.nv - 10)) _ _; rw [e']; exact l.2.2.2.2.2.2)
  have sim := Mk.vx_sim (X := f.X) (Z := mkV c f P TB D) (N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c (un ky) f q p) []) (dX := fun x => (kl f).x (pubV f (words dK f x))) (e := plM f P)
    (w1 := w1s (f.nU - 1)) (lb := D.gb + f.X + 64) (g := fun x => slotM f P TB (words dK f x)) n.1
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ j a b => wPm_ext sh j a b ⟨h.ok.2.1.ne.1, nt, by omega, by rw [n.1]; exact n.2.2.2.2.2.1, by show _ ≤ f.LN + 10; omega⟩⟩
    (fun x => have k := slotE_exact (words dK f x) h.ok.2.1 ⟨z.1, by show 9 + f.gg ≤ f.LN + 10; omega, z.2.2.2.2⟩ g.up g.run fun q m => ⟨(g.fit.k.2.2.2 q m).1, (g.fit.k.2.2.2 q m).2.1⟩
      ⟨⟨k.1.om, k.1.F, fun _ _ j a b => wKm_ext sh j a b (by show _ ≤ f.LN + 10; omega), k.1.pb⟩, k.2.Tb, k.2.kt⟩)
    (fun r j (a : r.length = 10 + lg f.nu) => w1_ext j (by omega) (by show _ ≤ f.LN + 10; omega)) (fun _ _ => rfl) rfl ⟨rfl, by show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega⟩
    (List.forall_mem_cons.mpr ⟨⟨fun x k => ge_ext _ _ _ _ (k.trans_le (Nat.pow_le_pow_right two_pos (l.2.2.2.1.fit m).2.2.1)), fun η k (l : k < 14) => by simp [lvM, Coin.lv, etaC, l]; omega⟩, o.2⟩) o.1
  refine (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, y.2.1, y.2.2.1, fun x k => (y.2.2.2 x k).trans (t.ml _ _ fun i j => ?_).symm⟩)
    (sim _ _ _ (safeM dK (un ky) h m fun x => pubV f (words dK f x))))
  have := g.len x k i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases e : x.2.2[go i]? with _ | _ | l
  exacts [Nat.zero_le _, Nat.one_le_two_pow, by simpa using this l e]
#print axioms safeMX
end ReferenceVerifier
end TowerProofs
