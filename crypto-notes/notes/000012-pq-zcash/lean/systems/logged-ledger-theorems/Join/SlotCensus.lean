import Join.CircuitTable
import Join.SingleSlotSixRounds
import Join.ShapeFits
/-! The census is proved for slots whose tables hold their children; the cells, monomials and hints of the format. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine.Car
section
variable {B K Gk Gm Rc V Sc : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Gm] [Fintype Sc] {ga : Gm → (Gk → K) → K} {P : Rc → (V → B) → Prop} (t : HLin ga P)
def HLin.lmap {V' : Type} (φ : (V' → B) →ₗ[B] V → B) : HLin ga fun r s => P r (φ s) :=
  ⟨t.Bf, t.Ve, t.Cn, t.ub, fun r e => ((t.a r e).1 ∘ₗ φ, (t.a r e).2), fun r f => t.γ r f ∘ₗ φ.restrictScalars F2,
    fun r w n => ((t.va r w n).1 ∘ₗ φ, (t.va r w n).2), t.g, fun r s => t.iff r (φ s)⟩
variable (sc : t.Cn ↪ Sc) (b : t.Bf → Fin 2) (sel : Gk → Option t.Ve)
/-- Conditions go to scalars, forms on bits to the two sets of hints, vectors share the wide row. -/
noncomputable def HLin.tests : Tests B K Gk Gm Rc V Sc :=
  ⟨fun r => Function.extend sc (t.a r) 0, fun r f => ∑ φ, if b φ = f then t.γ r φ else 0, fun r n => (sel n).elim 0 (t.va r · n),
    fun r => Function.extend sc (fun e => ∑ w, t.g r e w) 0⟩
theorem HLin.tests_iff {ub : Sc → Fin 2 → K} (hu : ∀ e φ, ub (sc e) (b φ) = t.ub e φ) (hz : ∀ e φ, ub e (b φ) ≠ 0 → ∃ x, sc x = e)
    (own : ∀ r e w j, t.g r e w j ≠ 0 → ∀ v v', (∀ n, sel n = some w → v n = v' n) → ga j v = ga j v') (r s) :
    (t.tests sc b sel).Hold ga ub r s ↔ P r s := by
  have f : ∀ e, ∑ f, ub e f * (t.tests sc b sel).γ r f s = ∑ φ, ub e (b φ) * t.γ r φ s := fun e => by
    simp only [HLin.tests, LinearMap.sum_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun φ _ => by rw [sum_eq_single (b φ) (fun f _ n => by simp [n.symm]) (by simp), if_pos rfl]
  have k : ∀ e, ∑ j, (∑ w, t.g r e w) j * ga j (fun n => ((t.tests sc b sel).va r n).ev s) =
      ∑ w, ∑ j, t.g r e w j * ga j fun n => (t.va r w n).ev s := fun e => by
    simp only [Finset.sum_apply, sum_mul]
    refine sum_comm.trans (sum_congr rfl fun w _ => sum_congr rfl fun j _ => ?_)
    by_cases z : t.g r e w j = 0
    exacts [by simp [z], congrArg _ (own r e w j z _ _ fun n x => by simp only [HLin.tests, x]; rfl)]
  rw [← t.iff, Tests.Hold]
  simp only [f, ← k, ← hu]
  refine ⟨fun h e => ?_, fun h e => ?_⟩
  · have := h (sc e); simp only [HLin.tests, sc.injective.extend_apply] at this ⊢; exact this
  by_cases m : ∃ x, sc x = e
  · obtain ⟨x, rfl⟩ := m; have := h x; simp only [HLin.tests, sc.injective.extend_apply] at this ⊢; exact this
  · have : ∀ φ, ub e (b φ) = 0 := fun φ => by_contra fun n => m (hz e φ n)
    simp [HLin.tests, Function.extend_apply' _ _ _ m, this, Af.ev]
end
section
variable {B K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : CompiledLine.Sys} {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} (Y : Bytes S (blocks p))
  {N : Sys F2 B K J I A1 A2 T2 E σ Q} (ts : List S.Ty) (Φ : List S.Rec → (Fin ts.length → S.Port) → Prop)
  {Ca Sc H Rr Ep JK : Type} [Fintype Ca] [Fintype Sc] [Fintype H] [Fintype Rr] [Fintype Ep] [Fintype JK] {hw : H → Fin 68 → K}
  {h : Holds N p hw Rr Ep} {c : Fin N.cb} (L : Grid Ca (Fin 2) ((Ca × Fam) ⊕ Sc) h c JK) {κ : Fin 8 → K} (hκ : LinearIndependent B κ)
  (Γ : List S.Rec → N.Gam) (slice : List S.Rec → ℕ → (A1 → T2 → K) → S.Body)
/-- Γ and the slices are those of a table on the grid L that holds the children. -/
structure Tabled extends Kin Y N ts Φ where
  T : Tab B K (Fin N.k) (Fin N.m) (List S.Rec) Ca Sc
  has : T.Has (L.ub ∘ .inr) toKin.all
  Γ_eq : ∀ l, Γ l = T.Γ L hκ l
  slice_eq : ∀ l (j : Fin _) Ω, slice l j Ω = has.slice L l Ω j
variable {Y ts Φ L hκ Γ slice} (s : Tabled Y ts Φ L hκ Γ slice) (ok : N.OK) (tr : N.tr = Algebra.trace F2 B) (co : N.co c = L.co)
  (U : N.U c = L.U) (u : ∀ z, L.ub (.inl z) = 0) {l : List S.Rec} (ad : l.map (·.id) = ts)
include ad in
theorem Tabled.dom (j : Fin ts.length) : l[j.1]? = some (l.getD j s.r0) ∧ (l.getD j s.r0).id = ts[j] := by
  have lt : j.1 < l.length := by simpa [← ad] using j.2
  simp [List.getElem?_eq_getElem lt, ← ad]
include ok tr co U u ad
include s in
theorem Tabled.sound {W} (e : N.Eqs W c (Γ l) 0) : (∀ j r, l[j]? = some r → S.Check r (slice l j (N.word W c))) ∧
    Φ l fun j => (slice l j (N.word W c)).y := by
  rw [s.Γ_eq] at e
  obtain ⟨a, b⟩ := (s.has.closure L hκ ok tr co U (funext (Sum.rec u fun _ => rfl)) fun j => (s.dom ad j).2).1 W e
  refine ⟨fun j r hj => ?_, by simpa only [s.slice_eq] using b⟩
  have lt : j < ts.length := by simpa [← ad] using (List.getElem?_eq_some_iff.mp hj).1
  have := (a ⟨j, lt⟩).2
  rwa [← s.slice_eq, ← Option.some.inj (hj.symm.trans (s.dom ad ⟨j, lt⟩).1)] at this
theorem Tabled.complete (x : s.has.Exact) (b : Fin ts.length → S.Body) (hΦ : Φ l fun j => (b j).y)
    (hb : ∀ j r, l[j.1]? = some r → (s.lay j).Range r ∧ S.Check r (b j) ∧ ∃ u ys, (s.lay j).Shows r u ys (b j)) :
    ∃ W0 : _ → Fin N.k → F2, ∀ W, (∀ x, W (L.pr x) = W0 x) → N.Eqs W c (Γ l) 0 := by
  have := fun j => let ⟨a, c, _, _, f⟩ := hb j _ (s.dom ad j).1; (s.ver j).onto (s.dom ad j).2 a f c
  choose d hd τ using this
  obtain ⟨W0, w⟩ := (s.has.closure L hκ ok tr co U (funext (Sum.rec u fun _ => rfl)) fun j => (s.dom ad j).2).2 x (fun x => d x.1 x.2)
    ⟨fun j => ⟨(hb j _ (s.dom ad j).1).1, hd j⟩, (congrArg (Φ l) (funext τ)).mpr hΦ⟩
  exact ⟨W0, fun W x => by rw [s.Γ_eq]; exact (w W x).1⟩
omit ok tr co U u ad
section
variable {id} {L : Lay Y id} (n : L.Neat) (qn : L.Q → ℕ)
/-- Calls by number: (0, i, k) inner, (1, i, k) the string of round i and its climb, (2, q, k) column q; then the block. -/
def Lay.Neat.Ok : ℕ × ℕ × ℕ → ℕ → Prop
  | (0, i, k), b => i ≤ S.last id ∧ k < L.nP i ∧ 68 * b < L.lp i k
  | (1, i, 0), b => i ≤ S.last id ∧ (n.grow → i = S.last id) ∧ 68 * b < L.lb i
  | (1, i, k + 1), b => i ≤ S.last id ∧ k < L.cap i ∧ 68 * b < L.ln i k
  | (2, q, 0), b => q ∈ Set.range qn ∧ 68 * b < L.tl.length
  | (2, q, k + 1), b => q ∈ Set.range qn ∧ k < S.depth id ∧ 68 * b < (Y.tc id k).length
  | _, _ => False
def Lay.num (g : L.Sg) : ℕ × ℕ × ℕ := (L.code g).elim _root_.id fun z => (2, qn z.1, z.2)
theorem Lay.num_inj (i : Function.Injective qn) : Function.Injective (L.num qn) := fun g g' e => L.code_inj (by
  rcases g with g | g | g <;> rcases g' with g' | g' | g' <;> simp only [Lay.num, Lay.code, Sum.elim_inl, Sum.elim_inr, _root_.id,
    Prod.mk.injEq, i.eq_iff, Sum.inl.injEq, Sum.inr.injEq, true_and] at e ⊢ <;> first | exact e | omega)
theorem Lay.Neat.fits {g b} (t : n.top g = g) (l : 68 * b < L.len g) : n.Ok qn (L.num qn g) b := by
  rcases g with ⟨i, k⟩ | ⟨i, _ | k, m⟩ | ⟨q, _ | k, m⟩
  exacts [⟨Nat.le_of_lt_succ i.2, k.2, l⟩, ⟨Nat.le_of_lt_succ i.2, fun g => by rw [Lay.Neat.top, if_pos g] at t; cases t; rfl, l⟩,
    ⟨Nat.le_of_lt_succ i.2, Nat.lt_of_succ_lt_succ m, l⟩, ⟨⟨_, rfl⟩, l⟩, ⟨⟨_, rfl⟩, Nat.lt_of_succ_lt_succ m, l⟩]
end
noncomputable abbrev Kin.wires (k : Kin Y N ts Φ) (n : ∀ j, (k.lay j).Neat) : k.all.Wires :=
  (HL.Wires.all (fun j => (n j).wires (k.ver j)) _).also _ _
noncomputable def Kin.cells (k : Kin Y N ts Φ) (n : ∀ j, (k.lay j).Neat) (qn : ∀ j, (k.lay j).Q ↪ ℕ) (f : ℕ → ℕ × ℕ × ℕ → ℕ → Ca)
    (inj : ∀ j j' c c' b b', (n j).Ok (qn j) c b → (n j').Ok (qn j') c' b' → f j c b = f j' c' b' → j = j' ∧ c = c' ∧ b = b') :
    (k.wires n).Ca ↪ Ca := ⟨fun x => f x.1.1.1 (Lay.num (qn _) x.1.1.2) x.1.2, by
  have o : ∀ x : (k.wires n).Ca, (n _).Ok (qn _) (Lay.num (qn _) x.1.1.2) x.1.2 := fun x => (n _).fits _ (eq_of_heq (Sigma.mk.inj x.2).2)
    (by have := (k.wires n).whole x.1.1; have := x.1.2.2; show _ < k.all.len x.1.1; dsimp only at *; omega)
  rintro ⟨⟨⟨j, g⟩, b⟩, t⟩ ⟨⟨⟨j', g'⟩, b'⟩, t'⟩ e
  obtain ⟨rfl, x, y⟩ := inj _ _ _ _ _ _ (o ⟨_, t⟩) (o ⟨_, t'⟩) e
  cases Lay.num_inj _ (qn _).injective x; cases Fin.ext y; rfl⟩
variable (L hκ) in
/-- Children with neat layouts, tests for what is left and cells for their calls have such a table, with any weights on fixed zeros. -/
theorem Kin.tabled (k : Kin Y N ts Φ) (n : ∀ j, (k.lay j).Neat) (t : Tests B K (Fin N.k) (Fin N.m) (List S.Rec) k.all.X Sc)
    (ht : ∀ l d, t.Hold (gates N) (L.ub ∘ .inr) l d ↔ (∀ j, (k.lay j).Range (l.getD j k.r0) ∧
      (k.ver j).A (l.getD j k.r0) fun x => d ⟨j, .inl x⟩) ∧ ∀ e, (k.aφ l e).ev d = 0) (δ δ') (b0 : S.Body) :
    ∀ ι : (k.wires n).Ca ↪ Ca, ∃ sl, ∃ s : Tabled Y ts Φ L hκ (((((k.wires n).tab t).cells ι).keep δ δ').Γ L hκ) sl, s.toKin = k ∧ s.has.Exact :=
  fun ι => let m := (((HL.Wires.has _ t fun l d _ => (ht l d).mp).cells ι).keep δ δ')
    ⟨fun l j Ω => if x : j < ts.length then m.slice L l Ω ⟨j, x⟩ else b0, ⟨k, _, m, fun _ => rfl, fun _ j _ => dif_pos j.2⟩, rfl,
      Tab.Has.keep_exact _ _ _ (Tab.Has.cells_exact _ _ (HL.Wires.exact _ t fun l d _ => (ht l d).mpr))⟩
end

/-! Cells (lane, group); variables wa, lt, lq | wg, ul | s, UF0, UF1, LX, uz; an equation has at most one of each class. -/
abbrev Cell (j : ℕ) := Fin (63 + 1) × Fin j
abbrev Sc := Option (Fin 64) × Option (Fin 320)
abbrev V1 := Fin 64 ⊕ Unit ⊕ Fin 64
abbrev V3 := Fin 320 ⊕ Fin 64 ⊕ Fin 64 ⊕ Fin 4 ⊕ Fin 64
abbrev Vr (j : ℕ) := V1 ⊕ (Fin j ⊕ Fin 26) ⊕ V3
abbrev Eqn (j : ℕ) := Option V1 × Option (Fin j ⊕ Fin 26) × Option V3
noncomputable def mon3 {α β γ : Type} (e : Option α × Option β × Option γ) : α ⊕ β ⊕ γ →₀ ℕ := e.1.elim 0 (fun x => .single (.inl x) 1) +
  e.2.1.elim 0 (fun x => .single (.inr (.inl x)) 1) + e.2.2.elim 0 fun x => .single (.inr (.inr x)) 1
theorem mon3_inj {α β γ : Type} : Function.Injective (mon3 (α := α) (β := β) (γ := γ)) := fun a b e => by
  have k : ∀ e : Option α × Option β × Option γ, (∀ x, mon3 e (.inl x) = 1 ↔ x ∈ e.1) ∧ (∀ x, mon3 e (.inr (.inl x)) = 1 ↔ x ∈ e.2.1) ∧
      ∀ x, mon3 e (.inr (.inr x)) = 1 ↔ x ∈ e.2.2 := by
    rintro ⟨_ | _, _ | _, _ | _⟩ <;> simp [mon3, Finsupp.single_apply]
  exact Prod.ext (Option.ext fun x => ((k a).1 x).symm.trans (e ▸ (k b).1 x)) (Prod.ext
    (Option.ext fun x => ((k a).2.1 x).symm.trans (e ▸ (k b).2.1 x)) (Option.ext fun x => ((k a).2.2 x).symm.trans (e ▸ (k b).2.2 x)))
theorem mon3_deg {α β γ : Type} (e : Option α × Option β × Option γ) : (mon3 e).sum (fun _ n => n) ≤ 3 := by
  rcases e with ⟨_ | _, _ | _, _ | _⟩ <;> simp [mon3, Finsupp.sum_add_index']
/-- What multiplies rho: phase s48-51, junctions s0-38, capacity s39-42, UF0, s43, UF1, links s44-47, LX. -/
def v3 : Ep2 ⊕ Fin 4 ⊕ Fam → V3
  | .inl (.inl o) => .inl ⟨48 + o, by omega⟩
  | .inl (.inr (e, .inl k)) => .inl ⟨13 * e + k, by omega⟩
  | .inl (.inr (e, .inr k)) => .inl ⟨13 * e + 9 + k, by omega⟩
  | .inr (.inl k) => .inl ⟨39 + k, by omega⟩
  | .inr (.inr (.inl p)) => .inr (.inl p)
  | .inr (.inr (.inr (.inl _))) => .inl 43
  | .inr (.inr (.inr (.inr (.inl p)))) => .inr (.inr (.inl p))
  | .inr (.inr (.inr (.inr (.inr (.inl k))))) => .inl ⟨44 + k, by omega⟩
  | .inr (.inr (.inr (.inr (.inr (.inr k))))) => .inr (.inr (.inr (.inl k)))
theorem v3_inj : Function.Injective v3 := by
  rintro ((a | ⟨a, c | c⟩) | a | a | a | a | a | a) ((b | ⟨b, d | d⟩) | b | b | b | b | b | b) e <;> simp only [v3, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, and_false, show ((43 : Fin 320) : ℕ) = 43 from rfl] at e ⊢ <;> omega
variable {j : ℕ}
def rho (x : Cell j) (v : Ep2 ⊕ Fin 4 ⊕ Fam) : Eqn j := (some (.inl x.1), some (.inl x.2), some (v3 v))
def pe : (Cell j × Ep2) ⊕ (Cell j × Fin 4) ⊕ Fin 1640 ⊕ (Cell j × Fam) ⊕ Sc ↪ Eqn j where
  toFun := Sum.elim (fun z => rho z.1 (.inl z.2)) (Sum.elim (fun z => rho z.1 (.inr (.inl z.2))) (Sum.elim
    (fun n => (some (.inr (.inl ())), some (.inr ⟨n / 64, by omega⟩), some (.inr (.inr (.inr (.inr ⟨n % 64, by omega⟩))))))
    (Sum.elim (fun z => rho z.1 (.inr (.inr z.2))) fun z => (z.1.map (.inr ∘ .inr), none, z.2.map .inl))))
  inj' := by
    rintro (a | a | a | a | a) (b | b | b | b | b) e <;> simp only [rho, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Option.some.injEq,
      v3_inj.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, Fin.mk.injEq, true_and] at e ⊢
    exacts [Prod.ext (Prod.ext e.1 e.2.1) e.2.2, Prod.ext (Prod.ext e.1 e.2.1) e.2.2, by omega, Prod.ext (Prod.ext e.1 e.2.1) e.2.2,
      Prod.ext (Option.map_injective (Sum.inr_injective.comp Sum.inr_injective) e.1) (Option.map_injective Sum.inl_injective e.2)]
/-- Row s of group g in column 4g + s; copy rows in columns 4j, 4j + 1; the wide row at lane 0 of column 4j + 2. -/
def pc : (Cell j × Fin 4) ⊕ Option (Fin 128) ↪ Fin (63 + 1) × Fin (4 * j + 3) where
  toFun := Sum.elim (fun z => (z.1.1, ⟨4 * z.1.2 + z.2, by omega⟩)) fun o =>
    o.elim (0, ⟨4 * j + 2, by omega⟩) fun i => (⟨i % 64, by omega⟩, ⟨4 * j + i / 64, by omega⟩)
  inj' := by
    rintro (⟨⟨a, g⟩, s⟩ | _ | a) (⟨⟨b, f⟩, t⟩ | _ | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Option.elim, Prod.mk.injEq,
      Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq] at e ⊢ <;> omega
/-- Hints at entries 1,604-1,619 and 1,624-1,639; entry n holds Y_(n mod 16). -/
def hn {n : ℕ} (h : n = 16) : Fin 2 × Fin n ↪ Fin 1640 where
  toFun z := ⟨1604 + 20 * z.1 + (z.2 + 12 - 4 * z.1) % 16, by omega⟩
  inj' a b e := by simp only [Fin.ext_iff, Prod.ext_iff] at e ⊢; omega
def Seen (n : Fin 1640) : Prop := n.1 < 1604 ∨ (1620 ≤ n.1 ∧ n.1 < 1624)
variable {B K ι : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype ι]
/-- The hints are read under s63 and s54. -/
noncomputable def ub2 (e : Sc) (φ : Fin 2) : K := if e = (none, some (![63, 54] φ)) then 1 else 0
open MvPolynomial in
theorem Kec.reads {k} (P : Kec B K ι (Fin 68) (Fin 4) k) {v v' : Fin k → K} (h : ∀ x, v (P.ρ x) = v' (P.ρ x)) (g) :
    eval v (P.gate g) = eval v' (P.gate g) := by
  rcases g with _ | ⟨_ | _, z⟩ <;> simp only [Kec.gate, map_sum, smul_eval, eval_map, ← aeval_def, Kec.side, Kec.mx, FlatLedger.Gate.mat,
    FlatLedger.Gate.chiInvS, FlatLedger.Gate.chiInv, FlatLedger.Gate.chiS, FlatLedger.Gate.chi, Kec.sta, Kec.con, Pi.add_apply, map_add, map_mul, map_one, map_smul,
    aeval_X, h]
end LoggedLedger
