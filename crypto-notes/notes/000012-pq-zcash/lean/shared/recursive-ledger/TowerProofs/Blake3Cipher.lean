import TowerProofs.LayoutReaders
import TowerProofs.TwoStageCells
import TowerProofs.BatchRelationRows
/-! BLAKE3's compression as an ideal cipher (key = block, state = cv and constants): bundles, classes, windows, links, and the step bound. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
section Gen
variable {Key Blk In : Type} [Fintype Key] [Fintype Blk] {J : ℕ}
/-- a set of values of one member has the same density among cells -/
theorem cell_density (j : Fin J) (S : Blk → Prop) {p : ℝ} (h : (#{y | S y} : ℝ) ≤ p * Fintype.card Blk) [Nonempty Blk] :
    (#{c : Fin J → Blk | S (c j)} : ℝ) ≤ p * Fintype.card (Fin J → Blk) := by
  have N0 : (0 : ℝ) < Fintype.card Blk := by exact_mod_cast Fintype.card_pos
  have := (Nat.cast_le (α := ℝ)).mpr (rf_fresh (In := Fin J) ∅ j (by simp) {y | S y})
  rw [show (rf (Fin J) Blk).con ∅ = univ from eq_univ_of_forall fun _ => (Ideal.mem_con _).mpr (by simp), card_univ] at this
  push_cast at this
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (this.trans ?_)) N0
  · congr 3; ext c; simp
  · rw [mul_right_comm]; convert mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) _)
end Gen

namespace BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
@[irreducible, instance] noncomputable def finK : Fintype K := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
def eD : D ≃ K × K × K × K := ⟨fun x => (x.a, x.b, x.c, x.d), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
@[irreducible, instance] noncomputable def finD : Fintype D := Fintype.ofEquiv _ eD.symm
def eO : Out ≃ D × D := ⟨fun x => (x.lo, x.hi), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
@[irreducible, instance] noncomputable def finO : Fintype Out := Fintype.ofEquiv _ eO.symm
def eI : In ≃ (D × D) × Out := ⟨fun x => ((x.m0, x.m1), ⟨x.cv, x.ct⟩), fun x => ⟨x.2.lo, x.2.hi, x.1.1, x.1.2⟩, fun _ => rfl, fun _ => rfl⟩
@[irreducible, instance] noncomputable def finI : Fintype In := Fintype.ofEquiv _ eI.symm
instance : Inhabited Out := ⟨⟨default, default⟩⟩
theorem card_K : Fintype.card K = 2 ^ 64 := by rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
theorem card_D : Fintype.card D = 2 ^ 256 := by rw [Fintype.card_congr eD]; simp only [Fintype.card_prod, card_K, ← pow_add]
theorem card_O : Fintype.card Out = 2 ^ 512 := by rw [Fintype.card_congr eO]; simp only [Fintype.card_prod, card_D, ← pow_add]
/-- the first 32 bytes of the output block -/
def low (y : Out) : D := ⟨y.lo.a ^^^ y.hi.a, y.lo.b ^^^ y.hi.b, y.lo.c ^^^ y.hi.c, y.lo.d ^^^ y.hi.d⟩
def dx (x y : D) : D := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
theorem dx_dx (x y : D) : dx (dx x y) y = x := by simp [dx, BitVec.xor_assoc]
/-- the 64-byte output block of a call with chaining value cv and final state y -/
def outp (cv : D) : Out ≃ Out := ⟨fun y => ⟨low y, dx y.hi cv⟩, fun o => ⟨dx o.lo (dx o.hi cv), dx o.hi cv⟩,
  fun y => by show Out.mk (dx (dx y.lo y.hi) (dx (dx y.hi cv) cv)) (dx (dx y.hi cv) cv) = y; simp only [dx_dx],
  fun o => by show Out.mk (dx (dx o.lo (dx o.hi cv)) (dx o.hi cv)) (dx (dx o.hi cv) cv) = o; simp only [dx_dx]⟩
theorem low_density (S : Finset D) : (#{y : Out | y.lo ∈ S} : ℝ) ≤ #S / 2 ^ 256 * Fintype.card Out := by
  have : #{y : Out | y.lo ∈ S} ≤ #(S ×ˢ (univ : Finset D)) := card_le_card_of_injOn eO (fun _ m => mem_product.mpr ⟨(mf.mp m).2, mem_univ _⟩) eO.injective.injOn
  rw [card_product, card_univ, card_D] at this
  rw [card_O]
  refine (Nat.cast_le.mpr this).trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, show 512 = 256 + 256 from rfl, pow_add]; field_simp; norm_num
/-- What a call is, read off its constants. last = the digest leaves the string (ROOT). -/
inductive Srt | junk | start (last : Bool) | more (last : Bool) | par (last : Bool) | col (first : Bool) | node | abs | bun | dig (r : ℕ) deriving DecidableEq
inductive Cl | fin | inner | col | tr | dig (r : ℕ) deriving DecidableEq
/-- Calls of the proof oracle G are keyed root calls of one full block with a counter from 2^16. gs = their sort by counter;
sqc = the counter of the squeezes that follow a step; key = all chaining values of squeezes; C0 = the values that start a chain. -/
structure Par where
  J : ℕ
  gs : K → Srt
  sqc : K → Option K
  sqc_ok : ∀ t t', sqc t = some t' → gs t = .abs ∧ gs t' = .bun ∧ 2 ^ 16 ≤ t'.toNat ∧ t'.toNat < 2 ^ 48
  key : Fin (J + 1) → D
  key_inj : Function.Injective key
  C0 : Finset D
def Wf (t : D) : Prop := t.a = 0xBB67AE856A09E667#64 ∧ t.b = 0xA54FF53A3C6EF372#64 ∧ t.c.toNat < 2 ^ 48 ∧ t.d.toNat < 2 ^ 40
def IsG (t : D) : Prop := Wf t ∧ 2 ^ 16 ≤ t.c.toNat ∧ t.d = 0x1B00000040#64
variable (π : Par)
abbrev Bn := Fin (π.J + 1) → Out
/-- output blocks: the bundle of a call, and the bundle of the squeezes on its new state -/
abbrev Cell := Bn π × Bn π
noncomputable def srt (t : D) : Srt := if IsG t then π.gs t.c else if Wf t then
    (if t.d.getLsbD 34 then .par (t.d.getLsbD 35) else if t.d.getLsbD 32 then .start (t.d.getLsbD 35) else .more (t.d.getLsbD 35)) else .junk
theorem srt_wf {t} (h : srt π t ≠ .junk) : Wf t := by_contra fun n => h (by rw [srt, if_neg fun g => n g.1, if_neg n])
theorem srt_bun {t} (h : srt π t = .bun) : 2 ^ 16 ≤ t.c.toNat := by
  unfold srt at h; split_ifs at h with g; exact g.2.1
def Srt.cl : Srt → Option Cl
  | junk | bun => none
  | start l | more l | par l => some (if l then .fin else .inner)
  | col _ => some .col
  | node => some .fin
  | abs => some .tr
  | dig r => some (.dig r)
noncomputable def names (z : In) : Srt → Cl → Finset D
  | .start _, .fin | .more _, .fin | .par _, .inner | .node, .fin | .node, .col | .abs, .fin | .abs, .dig _ | .start _, .dig _ | .more _, .dig _ | .dig _, .fin => {z.m0, z.m1}
  | .more _, .inner | .col false, .col | .abs, .tr => {z.cv}
  | .bun, .tr => {z.m0}
  | .dig r, .dig r' => if r = r' then {z.cv} else {z.m0, z.m1}
  | _, _ => ∅
@[reducible] noncomputable def sig : Sig In (Cell π) where
  C := Cl ⊕ In
  Dg := D
  cls z := ((srt π z.ct).cl.map .inl).getD (.inr z)
  dg e := (e.2.1 0).lo
  win z c := c.elim (names z (srt π z.ct)) fun _ => ∅
theorem names_card (z s c) : #(names z s c) ≤ 2 := by
  unfold names; split <;> first | exact card_le_two | simp | (split <;> first | exact card_le_two | simp)
theorem fst_density (S : Out → Prop) {p : ℝ} (h : (#{y | S y} : ℝ) ≤ p * Fintype.card Out) : (#{c : Cell π | S (c.1 0)} : ℝ) ≤ p * Fintype.card (Cell π) := by
  have : ({c : Cell π | S (c.1 0)} : Finset _) = ({c : Bn π | S (c 0)} : Finset _) ×ˢ univ := by ext; simp
  rw [this, card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by convert cell_density 0 S h) (by positivity)
theorem wt : (sig π).Wt (1 / 2 ^ 256) 3 2 where
  p0 := by positivity
  hp x d := by convert fst_density π (·.lo = d) (p := 1 / 2 ^ 256) (by simpa using low_density {d})
  hw c e := by
    refine (card_union_le _ _).trans (add_le_add (b := 1) (d := 2) ?_ ?_)
    · split <;> simp
    · cases c; exacts [names_card _ _ _, Nat.zero_le _]
  h0 x := by generalize (sig π).cls x = c; cases c; exacts [names_card _ _ _, Nat.zero_le _]
noncomputable def links : Links (sig π) where
  role z := match srt π z.ct with
    | .more _ | .col false => .more z.cv
    | .par _ => .join z.m0 z.m1
    | .dig _ => if z.cv ∈ π.C0 then .start else .more z.cv
    | _ => .start
  lk z := .inl (match srt π z.ct with | .col _ => .col | .dig r => .dig r | _ => .inner)
  more z d h := by
    show d ∈ names z (srt π z.ct) _
    split at h <;> (try split_ifs at h) <;> cases h <;> simp [*, names]
  join z l r h := by
    show l ∈ names z (srt π z.ct) _ ∧ r ∈ names z (srt π z.ct) _
    split at h <;> (try split_ifs at h) <;> cases h
    simp [*, names]
/-- the bundle and the place of a call: output blocks of one root call; squeezes on one state -/
noncomputable def own (z : In) : In × Fin (π.J + 1) :=
  if h : z.ct.d.getLsbD 35 = true ∧ z.ct.c.toNat < 2 ^ 16 ∧ z.ct.c.toNat < π.J + 1 then ({ z with ct := { z.ct with c := 0 } }, ⟨_, h.2.2⟩)
  else if h : srt π z.ct = .bun ∧ ∃ j, π.key j = z.cv then ({ z with cv := π.key 0 }, h.2.choose) else (z, 0)
theorem own_xof {z} {j : Fin (π.J + 1)} (r : z.ct.d.getLsbD 35 = true) (t : z.ct.c.toNat = j.val) (l : j.val < 2 ^ 16) : own π z = ({ z with ct := { z.ct with c := 0 } }, j) :=
  (dif_pos ⟨r, t ▸ l, t ▸ j.2⟩).trans (Prod.ext rfl (Fin.ext t))
theorem own_sq {z j} (s : srt π z.ct = .bun) (k : π.key j = z.cv) : own π z = ({ z with cv := π.key 0 }, j) := by
  have h : srt π z.ct = .bun ∧ ∃ j, π.key j = z.cv := ⟨s, j, k⟩
  rw [own, dif_neg fun g => absurd (srt_bun π s) (not_le.mpr g.2.1), dif_pos h, π.key_inj (h.2.choose_spec.trans k.symm)]
theorem own_plain {z} (s : srt π z.ct ≠ .bun) (h : z.ct.d.getLsbD 35 = false ∨ z.ct.c = 0 ∨ 2 ^ 16 ≤ z.ct.c.toNat) : own π z = (z, 0) := by
  unfold own; split_ifs with a b
  · rcases h with h | h | h
    · rw [a.1] at h; cases h
    · exact Prod.ext (by rw [← h]) (Fin.ext (show z.ct.c.toNat = 0 by rw [h]; rfl))
    · omega
  · exact (s b.1).elim
  · rfl
theorem own_inj : Function.Injective (own π) := by
  let un : In × Fin (π.J + 1) → In := fun p => if p.1.ct.d.getLsbD 35 = true ∧ p.1.ct.c = 0 then { p.1 with ct := { p.1.ct with c := .ofNat 64 p.2 } }
    else if srt π p.1.ct = .bun ∧ p.1.cv = π.key 0 then { p.1 with cv := π.key p.2 } else p.1
  refine Function.LeftInverse.injective (g := un) fun z => ?_
  have nz : ¬ (z.ct.d.getLsbD 35 = true ∧ z.ct.c.toNat < 2 ^ 16 ∧ z.ct.c.toNat < π.J + 1) → ¬ (z.ct.d.getLsbD 35 = true ∧ z.ct.c = 0) := fun a g =>
    a ⟨g.1, by rw [g.2]; decide, by rw [g.2]; exact Nat.succ_pos _⟩
  unfold own; split_ifs with a b
  · exact (if_pos ⟨a.1, rfl⟩).trans (by simp)
  · exact (if_neg (nz a)).trans ((if_pos ⟨b.1, rfl⟩).trans (by simp only [b.2.choose_spec]))
  · exact (if_neg (nz a)).trans (if_neg fun g => b ⟨g.1, 0, g.2.symm⟩)
theorem own_wf {z} (h : Wf (own π z).1.ct) : Wf z.ct := by
  unfold own at h; split_ifs at h with a b
  exacts [⟨h.1, h.2.1, by omega, h.2.2.2⟩, h, h]
/-- Real keys are blocks; further keys pad short bundles. Inputs on the right are padding bundles with no real point. -/
noncomputable def bun : Bun ((D × D) ⊕ (In ⊕ In) × Fin (π.J + 1)) Out (In ⊕ In) (π.J + 1) where
  pt z j := if h : ∃ p, (Sum.inl (own π p).1, (own π p).2) = (z, j) then (.inl (eI h.choose).1, (eI h.choose).2) else (.inr (z, j), default)
  inj {z j z' j'} e := by
    split_ifs at e with h h' h' <;> replace e := Prod.mk.inj e
    · exact Prod.mk.inj (h.choose_spec.symm.trans ((congrArg (fun p => ((Sum.inl (own π p).1 : In ⊕ In), (own π p).2)) (eI.injective (Prod.ext (Sum.inl.inj e.1) e.2))).trans h'.choose_spec))
    · cases e.1
    · cases e.1
    · exact Prod.mk.inj (Sum.inr.inj e.1)
  Real k := k.isLeft
  own p := (.inl (own π (eI.symm (p.1.elim id fun _ => default, p.2))).1, (own π (eI.symm (p.1.elim id fun _ => default, p.2))).2)
  own_pt k x r := by
    cases k with
    | inr => cases r
    | inl k =>
      have h : ∃ p, ((Sum.inl (own π p).1 : In ⊕ In), (own π p).2) = (.inl (own π (eI.symm (k, x))).1, (own π (eI.symm (k, x))).2) := ⟨_, rfl⟩
      have e := Prod.mk.inj h.choose_spec
      exact (dif_pos h).trans (congrArg (fun p => ((Sum.inl (eI p).1 : (D × D) ⊕ (In ⊕ In) × Fin (π.J + 1)), (eI p).2)) (own_inj π (Prod.ext (Sum.inl.inj e.1) e.2)))
noncomputable def sq (z : In) (y : Bn π) : In ⊕ In := if IsG z.ct then
  (match π.sqc z.ct.c with | some t => .inl ⟨π.key 0, { z.ct with c := t }, (y 0).lo, ⟨0, 0, 0, 0⟩⟩ | none => .inr z) else .inr z
theorem sq_cases (z y) : sq π z y = .inr z ∨ srt π z.ct = .abs ∧ ∃ u, sq π z y = .inl u ∧ srt π u.ct = .bun ∧ u.m0 = (y 0).lo := by
  unfold sq; split_ifs with g
  · split
    · next t e =>
      obtain ⟨a, b, c, d⟩ := π.sqc_ok _ _ e
      exact .inr ⟨(if_pos g).trans a, _, rfl, (if_pos ⟨⟨g.1.1, g.1.2.1, d, g.1.2.2.2⟩, c, g.2.2⟩).trans b, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
noncomputable def ρ : ℝ := 1 + 1 / 2 ^ 256
theorem rho_ok (hJ : π.J + 1 ≤ 2 ^ 40) : 2 ^ 131 * (π.J + 1) < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (π.J + 1 : ℕ) * (π.J + 1 : ℕ) : ℝ) := by
  have J2 : ((π.J + 1 : ℕ) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hJ
  rw [card_O]
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hJ) (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
  have : ((2 ^ 131 : ℕ) : ℝ) * (π.J + 1 : ℕ) * (π.J + 1 : ℕ) ≤ 2 ^ 131 * 2 ^ 40 * 2 ^ 40 := by rw [Nat.cast_pow]; gcongr; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left this _) (by unfold ρ; positivity))
  set_option exponentiation.threshold 600 in norm_num [ρ]
theorem rho1 : 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
variable (hJ : π.J + 1 ≤ 2 ^ 40)
@[reducible] noncomputable def pw0 : Pw (In ⊕ In) (Bn π) ρ (2 ^ 131) :=
  (bun π).pw (zero_le_one.trans rho1) (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).1
noncomputable def post (z : In ⊕ In) : Bn π ≃ Bn π := Equiv.piCongrRight fun j => outp ((bun π).pt z j).2.lo
@[reducible] noncomputable def pw := (pw0 π hJ).map (post π)
/-- the cipher's value at a call -/
def enc (ω : (pw π hJ).Ω) (z : In) : Out := ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩
theorem cell_own (ω z) : (pw π hJ).fw ω (.inl (own π z).1) (own π z).2 = outp z.cv (enc π hJ ω z) :=
  congrArg (fun p => outp p.2.lo (ω p.1 p.2)) ((bun π).own_pt (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ rfl)
/-- Queries: a forward call z, or a backward call (block, state). Each is answered with the whole cell. -/
noncomputable def two : (pw π hJ).Two In (In ⊕ (D × D) × Out) where
  emb := .inl
  inj := Sum.inl_injective
  sq := sq π
  src ω q := (own π (q.elim id fun q => eI.symm (q.1, (ω (.inl q.1))⁻¹ q.2))).1
  src_eq ω ω' q h := by
    rcases q with z | ⟨k, y⟩
    · rfl
    · have := congrFun h (own π (eI.symm (k, (ω' (.inl k))⁻¹ y))).2
      have := (outp _).injective ((cell_own π hJ ω _).symm.trans (this.trans (cell_own π hJ ω' _)))
      exact congrArg (fun x => (own π (eI.symm (k, x))).1) (Equiv.Perm.inv_eq_iff_eq.mpr (this.trans ((ω' (.inl k)).apply_symm_apply y)).symm)
/-- The ideal model: a uniform cipher on 512-bit states under 512-bit keys -/
@[reducible] noncomputable def ideal := (two π hJ).ideal
/-- the entry shows the call g -/
def Shows (e : In × Cell π) (g : In × Out) : Prop := e.1 = (own π g.1).1 ∧ e.2.1 (own π g.1).2 = outp g.1.cv g.2
/-- the log of single calls -/
def prim (B : Log In (Cell π)) : Log In Out := fun g => ∃ e, B e ∧ Shows π e g
theorem shows_fwd (ω z) : Shows π ((ideal π hJ).ans ω (.inl z)) (z, enc π hJ ω z) := ⟨rfl, cell_own π hJ ω z⟩
/-- second parts agree with the logged squeezes -/
def Law (B : Log In (Cell π)) : Prop := ∀ e e', B e → B e' → sq π e.1 e.2.1 = .inl e'.1 → e.2.2 = e'.2.1
theorem law {ω B} (h : ∀ e, B e → (ideal π hJ).Gr ω e) : Law π B := fun e e' m m' s => by
  rw [← h e' m']; rw [← h e m] at s ⊢; exact congrArg ((pw π hJ).fw ω) s
noncomputable def lift {α : Type} : OP In Out α → OP In (Cell π) α
  | .ret a => .ret a
  | .ask z k => .ask (own π z).1 fun c => lift (k ((outp z.cv).symm (c.1 (own π z).2)))
theorem runs_lift {α : Type} {B} {p : OP In Out α} {a} : (lift π p).Runs B a ↔ p.Runs (prim π B) a := by
  induction p with
  | ret => exact ⟨fun h => by cases h; exact .ret, fun h => by cases h; exact .ret⟩
  | ask z k ih =>
    constructor
    · intro h; cases h with | ask m r => exact .ask ⟨_, m, rfl, (Equiv.apply_symm_apply _ _).symm⟩ ((ih _).mp r)
    · intro h; cases h with | ask m r => obtain ⟨⟨_, c⟩, m, rfl, e⟩ := m; exact .ask m ((ih _).mpr (by simp only at e; rw [e, Equiv.symm_apply_apply]; exact r))
theorem prim_own {B z y u j} (o : own π z = (u, j)) (h : prim π B (z, y)) : ∃ c, B (u, c) ∧ c.1 j = outp z.cv y := by
  obtain ⟨⟨z', c⟩, m, a, b⟩ := h
  simp only [o] at a b; exact ⟨c, a ▸ m, b⟩
theorem wf_density : (#{x : Out | Wf x.hi} : ℝ) ≤ 1 / 2 ^ 168 * Fintype.card Out := by
  have : #{x : Out | Wf x.hi} ≤ #((univ : Finset D) ×ˢ range (2 ^ 48) ×ˢ range (2 ^ 40)) := by
    refine card_le_card_of_injOn (fun x => (x.lo, x.hi.c.toNat, x.hi.d.toNat)) (fun x m => ?_) fun x m x' m' e => ?_
    · have := (mf.mp m).2
      rw [mem_coe, mem_product, mem_product, mem_range, mem_range]; exact ⟨mem_univ _, this.2.2.1, this.2.2.2⟩
    · have h := (mf.mp m).2; have h' := (mf.mp m').2
      obtain ⟨_, ⟨_, _, _, _⟩⟩ := x; obtain ⟨_, ⟨_, _, _, _⟩⟩ := x'
      simp only [Prod.mk.injEq, BitVec.toNat_inj] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      cases h.1.trans h'.1.symm; cases h.2.1.trans h'.2.1.symm; rfl
  rw [card_product, card_product, card_univ, card_D, card_range, card_range, ← pow_add, ← pow_add] at this
  rw [card_O]
  refine (Nat.cast_le.mpr this).trans (le_of_eq ?_)
  rw [Nat.cast_pow, Nat.cast_pow, show 512 = 168 + (256 + (48 + 40)) from rfl, pow_add _ 168]; field_simp; norm_num
theorem L1_none {D z d} (s : (srt π z.ct).cl = none) (f : ∀ e ∈ D, e.1 ≠ z) : d ∉ (sig π).L1 D z := fun m => by
  have cz : (sig π).cls z = .inr z := by simp [sig, s]
  rw [Sig.L1, cz] at m
  simp only [Sig.forb, mem_union, mem_biUnion] at m
  rcases m with m | ⟨e, me, m | m⟩
  · exact notMem_empty _ m
  · split_ifs at m with q
    · refine f e me ?_
      cases g : (srt π e.1.ct).cl <;> simp [g] at q; exact q
    · exact notMem_empty _ m
  · exact notMem_empty _ m
theorem late_L1 {D z c} (f : ∀ e ∈ D, e.1 ≠ z) (l : (two π hJ).Late D z c.1) : (sig π).dg (z, c) ∈ (sig π).L1 D z := by
  have l : sq π z c.1 = .inl z ∨ ∃ e ∈ D, sq π z c.1 = .inl e.1 ∨ sq π z c.1 = sq π e.1 e.2.1 := l
  rcases sq_cases π z c.1 with a | ⟨s, u, a, su, m0⟩ <;> rw [a] at l
  · rcases l with l | ⟨e, m, l | l⟩
    · cases l
    · cases l
    · rcases sq_cases π e.1 e.2.1 with b | ⟨-, _, b, -⟩ <;> rw [b] at l <;> cases l
      exact (f e m rfl).elim
  · have cz : (sig π).cls z = .inl .tr := by simp [sig, s, Srt.cl]
    rw [Sig.L1, cz]
    rcases l with l | ⟨e, m, l | l⟩
    · cases l; rw [s] at su; cases su
    · cases l
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, m, mem_union_right _ (by simp [su, names, m0])⟩)
    · rcases sq_cases π e.1 e.2.1 with b | ⟨se, _, b, -, n0⟩ <;> rw [b] at l <;> cases l
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, m, mem_union_left _ (by simp [se, Srt.cl, ← m0, ← n0])⟩)
/-- The step bound for any event R that, off L1, is entered only through a set Nw of cells. -/
theorem stepL {R : Finset (In × Cell π) → Prop} {Nw : Finset (In × Cell π) → In × Cell π → Prop} {ε κ : ℝ} (he : 1 / 2 ^ 168 ≤ ε) (k0 : 0 ≤ κ)
    (L : Finset (In × Cell π) → In → Finset Rows.D) (sub : ∀ D x, (sig π).L1 D x ⊆ L D x) (cd : ∀ D x, #(L D x) ≤ 2 + 3 * #D) (nn : ∀ D x, (srt π x.ct).cl = none → L D x ⊆ (sig π).L1 D x)
    (flip : ∀ D n, (sig π).dg n ∉ L D n.1 → R (insert n D) → R D ∨ Nw D n)
    (hB : ∀ D x, (#{y | Nw D (x, y)} : ℝ) ≤ (ε + κ * #D) * Fintype.card (Cell π)) (hw : ∀ D e, Nw D e → (srt π e.1.ct).cl ≠ none) :
    (ideal π hJ).Step R (2 ^ 130) (ρ ^ 2 * (ε + 2 / 2 ^ 256)) (ρ ^ 2 * (κ + 3 / 2 ^ 256)) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  refine (two π hJ).step (ν := 1 / 2 ^ 168) (by norm_num) rho1 (by positivity) (by positivity) (he.trans (le_add_of_nonneg_right (by positivity))) (srt π ·.ct ≠ .junk)
    (fun q => ?_) (fun D z n f => ?_) fun D z c j f h => ?_
  · rcases q with z | ⟨k, y⟩
    · exact .inl ⟨(own π z).1, fun _ => rfl⟩
    · refine .inr fun D hD => ?_
      have := (bun π).inv_set (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 (by positivity) (Wf ·.hi) (k := .inl k) rfl y wf_density
        (D.image fun e => (e.1, (post π e.1).symm e.2)) (card_image_le.trans_lt hD)
      have e : (pw π hJ).con D = (bun π).ideal.con (D.image fun e => (e.1, (post π e.1).symm e.2)) := by rw [Pw.map_con]; ext; rw [Pw.mem_con, Ideal.mem_con]
      rw [e]
      exact le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨(mf.mp m).1, forall_mem_image.mpr (mf.mp m).2.1, own_wf π (srt_wf π (mf.mp m).2.2)⟩)) this
  · have h1 := Sig.hit_card (wt π).hp z (L D z)
    have h2 : (#(L D z) : ℝ) ≤ (2 : ℕ) + (3 : ℕ) * #D := by exact_mod_cast cd D z
    have h3 := add_le_add (hB D z) (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)))
    rw [← Nat.cast_add] at h3
    refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by push_cast; ring)))
    simp only [mem_union, mf, mem_univ, true_and] at m ⊢
    exact or_iff_not_imp_right.mpr fun g => (flip D (z, c) g (m.resolve_right fun l => g (sub _ _ (late_L1 π hJ f l)))).resolve_left n
  · have s : (srt π z.ct).cl = none := by
      rcases j with j | ⟨z', y, j⟩
      · rw [not_not.mp j]; rfl
      · rcases sq_cases π z' y with a | ⟨-, u, a, s, -⟩ <;> cases a.symm.trans j
        rw [s]; rfl
    exact (flip D (z, c) (fun m => L1_none π s f (nn _ _ s m)) h).resolve_right fun b => hw _ _ b s
theorem step' {R : Finset (In × Cell π) → Prop} {Nw : Finset (In × Cell π) → In × Cell π → Prop} {ε κ : ℝ} (he : 1 / 2 ^ 168 ≤ ε) (k0 : 0 ≤ κ)
    (flip : ∀ D n, (sig π).dg n ∉ (sig π).L1 D n.1 → R (insert n D) → R D ∨ Nw D n)
    (hB : ∀ D x, (#{y | Nw D (x, y)} : ℝ) ≤ (ε + κ * #D) * Fintype.card (Cell π)) (hw : ∀ D e, Nw D e → (srt π e.1.ct).cl ≠ none) :
    (ideal π hJ).Step R (2 ^ 130) (ρ ^ 2 * (ε + 2 / 2 ^ 256)) (ρ ^ 2 * (κ + 3 / 2 ^ 256)) :=
  stepL π hJ he k0 _ (fun _ _ => Subset.rfl) (Sig.L1_card (wt π).hw (wt π).h0) (fun _ _ _ => Subset.rfl) flip hB hw
theorem step {Bad : Log In (Cell π) → In × Cell π → Prop} {ε : ℝ} (he : 1 / 2 ^ 168 ≤ ε)
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → (srt π e.1.ct).cl ≠ none) :
    (ideal π hJ).Step ((sig π).Rb Bad) (2 ^ 130) (ρ ^ 2 * (ε + 2 / 2 ^ 256)) (ρ ^ 2 * (3 / 2 ^ 256)) := by
  have := step' π hJ (κ := 0) (Nw := fun D n => Bad ((sig π).Reach (· ∈ D) ((sig π).W n.1)) n) he le_rfl (fun D n g h => (Sig.flip g).mp h)
    (fun D x => by rw [zero_mul, add_zero]; convert hB ((sig π).Reach (· ∈ D) ((sig π).W x)) x) fun _ _ => hw _ _
  rwa [zero_add] at this
end BlakeCipher
end TowerProofs
