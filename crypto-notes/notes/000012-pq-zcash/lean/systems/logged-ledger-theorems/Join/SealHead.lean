import Join.SealTableTypes
import Join.LeafByteLayout
import Join.PressWorld
/-! Tie, Open and so heads and full items are hash-linear on bytes, for all three kinds of item. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real
variable {B K Cp Gk Gm Rc Bd : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype Gm]
/-- Fresh calls for each string; thin or batched. -/
theorem HL.type {Yy : Type} [Fintype K] [Fintype Gk] [Fintype Cp] [Fintype Yy] [DecidableEq Yy] [Inhabited Rc] {q : Gm → MvPolynomial Gk K}
    (d : ∀ j, (q j).totalDegree ≤ 4) {Z : Sponge B K Cp} {sg : _ ≃+ St B K (Fin Z.R) Cp} {k : Seal.Kp Yy} (hp : ∀ v, Z.p (sg v) = sg (k.perm 3 v))
    {Dom} {Good : Rc → Bd → Prop} (c : HL (fun j v => MvPolynomial.eval v (q j)) Z Dom Good) (bat : Bool) :
    ∃ (g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) Rc) (dec : Rc → (Fin g.C → Fin 5 × Yy → F2) → c.X → B), g.bat = bat ∧ g.s = Nat.card c.Ca ∧
      g.nr = g.s * (Nat.card Cp + Z.R) + Nat.card c.t.Cn ∧ ∀ ρ, Dom ρ → (∀ v, g.row ρ (fun m => Seal.up K (k.io (v m))) = 0 → Good ρ (c.body ρ (dec ρ v))) ∧
      ∀ u, Good ρ (c.body ρ u) → ∃ v : Fin _ → _, g.row ρ (fun m => Seal.up K (k.io (v m))) = 0 := by
  obtain ⟨g, e, a, b, n, h⟩ := net_type d c.prev Z.p sg hp c.test bat
  have el : ∀ r (s : _ → B) (t : _ ⊕ B), (t.map (c.ι r) id).elim s id = t.elim (s ∘ c.ι r) id := fun r s t => by cases t <;> rfl
  have i : ∀ r (v : Fin _ → _), g.row r (fun m => Seal.up K (k.io (v m))) = 0 ↔ c.Rows r fun x => sg (v (e x)) := fun r v => by
    rw [h, c.rows_iff]
    simp only [Prod.forall, el, c.ptok_eq]
    refine ⟨fun ⟨bl, x, y⟩ => ?_, fun ⟨x, y⟩ => ⟨_, c.chain x, y⟩⟩
    have z : ∀ w, c.dif w (fun x => sg (v (e x)), Z.p ∘ fun x => sg (v (e x))) = (bl w, 0) := fun w => sub_eq_iff_eq_add.2 (x w)
    obtain rfl : bl = _ := funext fun w => congrArg Prod.fst (z w).symm
    exact ⟨fun w => congrArg Prod.snd (z w), y⟩
  replace b := b.trans ((Nat.card_fin _).symm.trans (Nat.card_congr e.symm))
  exact ⟨g, fun r v => c.data r fun x => sg (v (e x)), a, b, n.trans (by
    show Nat.card (_ ⊕ c.Ca × Fin Z.R ⊕ c.t.Cn) = _
    simp only [b, Nat.card_sum, Nat.card_prod, Nat.card_fin]; ring), fun r hr =>
    ⟨fun v z => (c.eq hr).1 ((i r v).1 z), fun u z => ((c.eq hr).2.2 z).elim fun t y => ⟨fun m => sg.symm (t (e.symm m)), (i r _).2 (by simpa using y.1)⟩⟩⟩
variable {ga : Gm → (Gk → K) → K} {Dom : Rc → Prop} {Good : Rc → Bd → Prop}
/-- More strings on the data, and a test on data and their hashes. -/
noncomputable def HL.more {Z : Sponge B K Cp} (c : HL ga Z Dom Good) {Sg : Type} [Fintype Sg] (n : ℕ) (tok : Rc → Sg → List (c.X ⊕ B))
    (hn : ∀ r g, (tok r g).length = n) {Q : Rc → (c.X ⊕ Sg × Fin Z.σ → B) → Prop} (t : HLin ga Q) {G : Rc → Bd → Prop}
    (h : ∀ r d, Dom r → (Q r (Sum.elim d fun z => Z.H (spell d (tok r z.1)) z.2) ↔ G r (c.body r d))) : HL ga Z Dom fun r b => Good r b ∧ G r b where
  Sg := c.Sg ⊕ Sg
  X := c.X
  len := Sum.elim c.len fun _ => n
  tok r := Sum.elim (fun g => sub (fun v => .inl (v.map id fun z => (.inl z.1, z.2))) (c.tok r g)) fun g => sub (.inl ∘ .inl) (tok r g)
  len_eq r := by rintro (g | g) <;> simp [c.len_eq, hn]
  cover r x := let ⟨g, hg⟩ := c.cover r x; ⟨.inl g, List.mem_map.mpr ⟨_, hg, rfl⟩⟩
  rk := Sum.elim c.rk 0
  down r := by
    rintro (g | g) g' o h
    · obtain ⟨_ | ⟨a, b⟩, m, e⟩ := mem_sub.mp h <;> cases e
      exact c.down r g a b m
    · obtain ⟨_, -, ⟨⟩⟩ := mem_sub.mp h
  P := _
  t := (c.t.comap id fun _ => Sum.map id fun z => (Sum.inl z.1, z.2)).and (t.comap id fun _ => Sum.map id fun z => (Sum.inr z.1, z.2))
  body := c.body
  iff r u d x := and_congr (c.iff r _ d fun g o => (x (.inl g) o).trans (congrArg (Z.H · o) (spell_map _ _ _)))
    (Iff.trans (by
      refine iff_of_eq (congrArg (Q r) (funext ?_))
      rintro (_ | z); exacts [rfl, (x (.inr z.1) z.2).trans (congrArg (Z.H · z.2) (spell_map _ _ _))]) (h r (u ∘ .inl) d))
def HL.comap {Z : Sponge B K Cp} (c : HL ga Z Dom Good) {Rc' : Type} (f : Rc' → Rc) : HL ga Z (Dom ∘ f) (Good ∘ f) :=
  ⟨c.Sg, c.X, c.len, c.tok ∘ f, fun _ => c.len_eq _, fun _ => c.cover _, c.rk, fun _ => c.down _, _, c.t.comap f fun _ => id, c.body ∘ f,
    fun _ => c.iff _⟩
/-- What the hashing step takes of an item: its records. -/
def recs {S : CompiledLine.Sys} : Shown S → List S.Rec := Sum.elim (fun z => z.1.rc :: z.2.toList.map (·.rc)) (Sum.elim ([·]) ([·.rc]))
variable (K) in
/-- Items of a kind have some program: rows give data that pass; items in Fit have inputs that meet the rows. It serves to build instances and names no
program; the statements on programs are in CellTypesExist. -/
def Typed {Yy : Type} [Fintype K] [Fintype Yy] [DecidableEq Yy] (k : Seal.Kp Yy) {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
    (Z : Reads (F.heads is) P) (bat : Bool) (kind Fit : Shown S → Prop) (s n : ℕ) : Prop :=
  ∃ (g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) (List S.Rec)) (dec : _ → (Fin g.C → Fin 5 × Yy → F2) → Data F), g.bat = bat ∧ g.s = s ∧ g.nr = n ∧
    ∀ y, kind y → (∀ v, g.row (recs y) (fun m => Seal.up K (k.io (v m))) = 0 → Z.Passes (y.fill (dec (recs y) v))) ∧
      (Fit y → ∃ v : Fin _ → _, g.row (recs y) (fun m => Seal.up K (k.io (v m))) = 0)
theorem ids {S : CompiledLine.Sys} (r0 : S.Rec) {l : List S.Rec} {ts} (e : l.map (·.id) = ts) (j : Fin ts.length) : (l.getD j r0).id = ts[j] := by
  subst e
  rw [List.getD_eq_getElem _ _ (j.2.trans_eq (List.length_map _))]
  exact (List.getElem_map _).symm
namespace Frame
variable (sy : Byte × Byte ≃ B)
/-- π forgets bit 0 of a symbol, and no other. -/
def Low (π : B →ₗ[F2] K) : Prop := ∀ x y, π (sy x) = π (sy y) ↔ x.1.1 / 2 = y.1.1 / 2 ∧ x.2 = y.2
variable {sy} {π : B →ₗ[F2] K} (lo : Low sy π)
include lo in
theorem name_iff (s : Fin 32 → B) (N : ℕ) : N = nmf ⟨((hshB sy).symm s).1.take 32, by simp⟩ ↔ (N < 256 ^ 32 ∧ N % 2 = 1 - N / 2 % 2) ∧
    (∀ o : Fin 15, s ⟨o + 1, by omega⟩ = rdS sy (le 30 (N / 256 / 256)) o) ∧ π (s 0) = π (sy (.ofNat _ N, .ofNat _ (N / 256))) := by
  obtain ⟨⟨a, b⟩, e⟩ := sy.surjective (s 0)
  generalize hz : byts sy (List.ofFn fun o : Fin 15 => s ⟨o + 1, by omega⟩) = z
  have l : z.length = 30 := by rw [← hz]; simp
  have k : ((hshB sy).symm s).1.take 32 = a :: b :: z := by
    show (byts sy (List.ofFn (n := 16 + 16) s)).take 32 = _
    rw [List.ofFn_add (n := 16) (m := 16) (f := s), byts_app, List.take_left' (by simp), List.ofFn_succ, ← hz]
    exact congrArg (fun y : Byte × Byte => y.1 :: y.2 :: _) (sy.symm_apply_eq.2 e.symm)
  have v := l ▸ val_lt z
  have i : (∀ o : Fin 15, s ⟨o + 1, by omega⟩ = rdS sy (le 30 (N / 256 / 256)) o) ↔ le 30 (val z) = le 30 (N / 256 / 256) := by
    rw [show le 30 (val z) = z from l ▸ le_val z]
    exact ⟨fun h => hz.symm.trans ((congrArg _ (congrArg _ (funext h))).trans (byts_rd sy (le_len _ _))), fun h o => by rw [← h, ← hz, rd_byts]⟩
  simp only [nmf, k, val, i, ← e, lo _ _, Fin.ext_iff, Fin.val_ofNat]
  have := a.2; have := b.2
  exact ⟨fun h => ⟨by omega, congrArg _ (by omega), by omega⟩, fun ⟨x, y, w⟩ => by have := le_inj v (by omega) y; omega⟩
variable (ga) in
/-- The name test: one form on bits. -/
noncomputable def named (on : Rc → Prop) (N : Rc → ℕ) : HLin ga fun r (s : Fin 32 → B) => on r → N r = nmf ⟨((hshB sy).symm s).1.take 32, by simp⟩ :=
  ((HLin.pure ga fun r => on r → N r < 256 ^ 32 ∧ N r % 2 = 1 - N r / 2 % 2).and ((HLin.ties ga (fun _ (o : Fin 15) => (⟨o + 1, by omega⟩ : Fin 32)) fun r o =>
    if on r then .inr (rdS sy (le 30 (N r / 256 / 256)) o) else .inl (⟨o + 1, by omega⟩ : Fin 32)).and
    (Q := fun r s => on r → π (s 0) = π (sy (.ofNat _ (N r), .ofNat _ (N r / 256))))
    ⟨Unit, Empty, Unit, 1, fun r _ => (0, if on r then -π (sy (.ofNat _ (N r), .ofNat _ (N r / 256))) else 0),
      fun r _ => if on r then π ∘ₗ .proj 0 else 0, 0, 0, fun r s => by by_cases h : on r <;> simp [h, Af.ev, neg_add_eq_zero, eq_comm (a := π (s 0))]⟩)).congr
    fun r s => by rw [name_iff lo]; by_cases h : on r <;> simp only [h, if_true, if_false, Sum.elim_inl, Sum.elim_inr, id, true_imp_iff,
      false_imp_iff, implies_true, and_self]
def six {W : Type} (q : Ports W) : Fin 6 → W := ![q.y0 0, q.y0 1, q.y1 0, q.y1 1, q.B, q.B']
variable {L : Type} [Field L] {C : Car} {D : Std C} {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {V : Side L}
  (hV : V.fill = D.fill ∧ ∀ s, V.H s = hB sy p (31, s))
/-- **Tie**: six calls on words that the data hold. -/
noncomputable def tie (c : HL ga (blocks p) Dom Good) (w : Rc → Fin 6 → Fin 32 → c.X ⊕ B) (f : Rc → V.par.Form) (g : Rc → ℕ) (q : Bd → Ports (Wd 64))
    (h : ∀ r d k o, hshB sy (six (q (c.body r d)) k) o = (w r k o).elim d id) : HL ga (blocks p) Dom fun r b => Good r b ∧ Tie (f r) (g r) (q b) :=
  c.more (D.fl 64) (fun r k => D.fr sy (List.ofFn (w r k) ++ cs sy (zero 64)) (0 + 2 ^ 51 * 12)) (by simp)
    ((HLin.all fun k : Fin 6 => HLin.comap (V' := c.X ⊕ Fin 6 × Fin 32) (named ga lo (fun r => ![True, True, V.par.pb (f r).l, V.par.pb (f r).l, True, True] k) fun r =>
      ![(f r).N0 (2 * g r + 0), (f r).N0 (2 * g r + 1), (f r).N1 (2 * g r + 0), (f r).N1 (2 * g r + 1), (f r).sd.as[g r]?.getD 0,
        (f r).sd.as[prev (f r).sd.n (g r)]?.getD 0] k) id fun _ o => .inr (k, o)).and
      (HLin.linB ga (fun r (z : Fin 2 × Fin 32) => if V.par.pb (f r).l then 0 else (w r ⟨2 + z.1, by omega⟩ z.2).elim (fun x => .proj (.inl x)) 0)
        fun r z => if V.par.pb (f r).l then 0 else hshB sy z64 z.2 - (w r ⟨2 + z.1, by omega⟩ z.2).elim (fun _ => 0) id)) fun r d _ => by
    have a : ∀ k, (hshB sy).symm ((blocks p).H (spell d (D.fr sy (List.ofFn (w r k) ++ cs sy (zero 64)) (0 + 2 ^ 51 * 12)))) =
        V.par.h (.nm (six (q (c.body r d)) k)) := fun k => by
      rw [← D.fr_eq sy (L := [(six (q (c.body r d)) k).1, zero 64]) (by
        rw [spell_app, byts_app, cs_spell, byts_syms _ _ (by simp), spell, List.map_ofFn]
        exact congrArg₂ _ ((congrArg (byts sy ∘ List.ofFn) (funext fun o => (h r d k o).symm)).trans (byts_rd sy (wd_len _))) (List.append_nil _).symm),
        V.h_eq, hV.2, Side.enc, hV.1]
      rfl
    have b : ∀ (x : Option ℕ) y, x.getD 0 = V.par.name y ↔ x = some (V.par.name y) := fun x y => by
      have := name_pos (P := V.par) y
      cases x <;> simp; omega
    have e : ∀ k, (∀ o, ((w r k o).elim (fun x => LinearMap.proj (.inl x)) 0 : (c.X ⊕ Fin 6 × Fin 32 → B) →ₗ[B] B) (Sum.elim d fun z =>
        (blocks p).H (spell d (D.fr sy (List.ofFn (w r z.1) ++ cs sy (zero 64)) (0 + 2 ^ 51 * 12))) z.2) = hshB sy z64 o - (w r k o).elim (fun _ => 0) id) ↔
        six (q (c.body r d)) k = z64 := fun k => by
      rw [← (hshB sy).injective.eq_iff, funext_iff]
      exact forall_congr' fun o => by rw [h]; cases w r k o <;> simp [eq_sub_iff_add_eq]
    simp only [Function.comp_def, Sum.elim_inr, a, id]
    refine ⟨fun ⟨x, y⟩ => ⟨fun j l => ?_, fun u j l => ?_, (b _ _).1 (x 4 trivial), (b _ _).1 (x 5 trivial), fun u j l => ?_⟩,
      fun t => ⟨fun k => ?_, fun z => ?_⟩⟩
    · interval_cases j; exacts [x 0 trivial, x 1 trivial]
    · interval_cases j; exacts [x 2 u, x 3 u]
    · simp only [u, Bool.false_eq_true, if_false] at y
      interval_cases j; exacts [(e 2).1 fun o => y (0, o), (e 3).1 fun o => y (1, o)]
    · fin_cases k
      exacts [fun _ => t.n0 0 (by omega), fun _ => t.n0 1 (by omega), fun u => t.n1 u 0 (by omega), fun u => t.n1 u 1 (by omega),
        fun _ => (b _ _).2 t.a, fun _ => (b _ _).2 t.a']
    · split_ifs with u
      · rfl
      obtain ⟨j, o⟩ := z
      fin_cases j
      exacts [(e 2).2 (t.z1 (by simpa using u) 0 (by omega)) o, (e 3).2 (t.z1 (by simpa using u) 1 (by omega)) o]
theorem cut60 (x : Wd 64) (g : Str × ℕ × ℕ) (a : ℕ × ℕ) : ((g.1.length = 60 ∧ g.2 = 0) ∧ ∀ o : Fin 30, hshB sy x (o.castAdd 2) = rdS sy g.1 o) ↔
    (g.1, a + g.2) = (x.1.take 60, a) := by
  have e : x.1.take 60 = byts sy (List.ofFn fun o : Fin 30 => rdS sy x.1 o) := by
    conv_lhs => rw [← byts_rd sy (n := 30 + 2) x.2, List.ofFn_add, byts_app, List.take_left' (by simp)]
    rfl
  rw [e, Prod.ext_iff (x := (g.1, a + g.2))]
  exact ⟨fun ⟨h, b⟩ => ⟨(byts_rd sy (n := 30) h.1).symm.trans (congrArg _ (congrArg _ (funext b).symm)), h.2 ▸ add_zero _⟩,
    fun ⟨(h : g.1 = byts sy _), b⟩ => ⟨⟨by simp [h], add_eq_left.1 b⟩, fun o => by rw [h, rd_byts]; rfl⟩⟩
variable {R : Kit (bytes C)} (hR : R.h = hB sy p)
namespace LeafFmt
variable {id : C.Ty} (N : LeafFmt sy D R id)
/-- Symbol m of the ports. -/
noncomputable def pt (m : ℕ) : N.X ⊕ B := if h : m < N.n 0 2 ∧ ¬ N.zz 0 2 m then .inl (N.ex 0 2 ⟨⟨m, h.1⟩, h.2⟩) else .inr 0
theorem pt_eq (d m) : rdS sy (N.by' d 0 2) m = (N.pt m).elim d _root_.id := by
  rw [by', rd_seg, segL, LinearMap.pi_apply, pt]; split_ifs <;> rfl
/-- A head holds key, ports, nonces; rt and siblings. -/
abbrev HX := {x : N.X // x.1.1.1 = 0 ∧ x.1.2.1 ≠ 0 ∧ x.1.2.1 ≠ 3} ⊕ Option (Fin (D.dep id)) × Fin 32
noncomputable def ht (x : N.X) : N.HX ⊕ B := if h : _ then .inl (.inl ⟨x, h⟩) else .inr 0
def sib (d : N.HX → B) (k : ℕ) (o : Fin 32) : B := if h : _ then d (.inr (some ⟨k, h⟩, o)) else 0
noncomputable def head (r : R.sys.Rec) (d : N.HX → B) : (fm R D.w).Head := let e := fun x => (N.ht x).elim d _root_.id
  (some (R.pick id r.nv), ((N.by' e 0 1 ++ (D.nx r.hd).1, D.g id r.hd, 0), N.by' e 0 2, ((hshB sy).symm fun o => d (.inr (none, o))).1),
    N.pl r e 0 ((List.range (D.dep id)).map (N.sib d)))
variable (ga) in
/-- **Open**: c_1 and its climb. -/
noncomputable def opens : HL ga (blocks p) (fun r : R.sys.Rec => r.id = id) fun r η =>
    (fm R D.w).Opens r.id (grp (S := (framed R D.w).sys) r) η (r.st 0).d where
  Sg := Fin (D.dep id + 1)
  X := N.HX
  len := Fin.cases (D.fl (64 + N.nO)) fun _ => 68
  tok r := Fin.cases (sub (Sum.elim (fun x => (N.ht x).map .inl _root_.id) fun z => .inl (.inl (.inr (none, z.2)))) (N.tb r 0)) fun k =>
    sub (Sum.elim (fun x => (N.ht x).map .inl _root_.id) fun z => .inl (if z.1 = decide (D.plc id (some (R.pick id r.nv)) / 2 ^ k.1 % 2 = 1)
      then .inr (k.castSucc, z.2) else .inl (.inr (some k, z.2)))) (N.tn 0 k)
  len_eq r g := by
    induction g using Fin.cases
    exacts [(List.length_map _).trans ((N.lay hR).len_eq r 0 0).1, (List.length_map _).trans ((N.lay hR).len_eq r 0 _).2.2]
  cover r := by
    rintro (⟨x, h⟩ | ⟨_ | k, o⟩)
    · have e : (N.ht x).map (Sum.inl (β := Fin (D.dep id + 1) × Fin 32)) _root_.id = .inl (.inl (.inl ⟨x, h⟩)) := by rw [ht, dif_pos h]; rfl
      by_cases l : x.1.2.1 < 4
      · exact ⟨0, mem_sub.mpr ⟨.inl x, by simp [tb, h.1, -Fin.val_eq_zero_iff]; omega, e⟩⟩
      · exact ⟨.succ ⟨x.1.2 - 4, by omega⟩, mem_sub.mpr ⟨.inl x, by simp [tn, two, hs_mem, h.1, -Fin.val_eq_zero_iff]; omega, e⟩⟩
    · exact ⟨0, mem_sub.mpr ⟨.inr (true, o), by simp [tb, hs_mem], rfl⟩⟩
    · exact ⟨k.succ, mem_sub.mpr ⟨_, two_all (!decide (D.plc id (some (R.pick id r.nv)) / 2 ^ k.1 % 2 = 1), o), by simp⟩⟩
  rk := (·.1)
  down r g g' o := by
    induction g using Fin.cases <;> intro m <;> obtain ⟨x | x, -, e⟩ := mem_sub.mp m <;> simp only [Sum.elim_inl, Sum.elim_inr, ht] at e <;>
      (try split_ifs at e) <;> cases e
    exact Nat.lt_succ_self _
  P := _
  t := (HLin.pure ga fun r : R.sys.Rec => (r.st 0).d.1.length = 60 ∧ (r.st 0).d.2 = 0).and
    (HLin.ties ga (fun _ (o : Fin 30) => .inr (Fin.last _, o.castAdd 2)) fun r o => .inr (rdS sy (r.st 0).d.1 o))
  body := N.head
  iff r u e ru := by
    let d := fun x => (N.ht x).elim (u ∘ .inl) _root_.id
    have el : ∀ x, ((N.ht x).map .inl _root_.id).elim u _root_.id = d x := fun x => by dsimp only [d]; cases N.ht x <;> rfl
    have t := rise_fin (fun k => (blocks p).call (N.tn 0 k) d) le_rfl (j := D.plc id (some (R.pick id r.nv))) (o := fun k o => u (.inr (k, o)))
      (y := N.sib (u ∘ .inl)) fun k => funext fun o => by
        rw [ru, Fin.cases_succ, spell_map, Sponge.call]
        congr 2; funext x
        rcases x with x | ⟨b, o⟩
        · exact el x
        rcases Nat.mod_two_eq_zero_or_one (D.plc id (some (R.pick id r.nv)) / 2 ^ k.1) with c | c <;> cases b <;> simp [kids, c, sib]
    have z : (fun o => u (.inr (0, o))) = hshB sy (R.h (D.w.s0 id (N.head r (u ∘ .inl)).2.1)) := funext fun o => by
      rw [ru, Fin.cases_zero, spell_map, hR, hB, Equiv.apply_symm_apply]
      simp only [Wire.s0, show D.w.node id = false from N.node.1, cond_false]
      refine congrArg ((blocks p).H · o) ((congrArg (spell · _) (funext ?_ : _ = Sum.elim d fun z : Bool × Fin 32 => u (.inl (.inr (none, z.2))))).trans
        (D.fr_eq sy ?_).symm)
      · rintro (x | _); exacts [el x, rfl]
      rw [spell_app, spell_app, spell_app, byts_app, byts_app, byts_app, sg_eq, sg_eq, cs_eq, hs_eq sy ((hshB sy).symm fun o => u (.inl (.inr (none, o))))
        fun o => by rw [Equiv.apply_symm_apply]; rfl]
      simp [head, d]
    rw [z, show cl _ _ = Fin.last (D.dep id) from Fin.ext (min_self _)] at t
    replace t := t.trans (top_rise (Y := bytesB sy p D R hR) (N.nd_eq d 0) _ 0 _ _).symm
    subst e
    rw [Fmt.Opens, show grp (S := (framed R D.w).sys) r = (N.head r (u ∘ .inl)).1 from if_pos N.node.2, and_iff_right rfl, and_iff_right (show (fm R D.w).f0 r.id (N.head r (u ∘ .inl)).2.1 from ⟨(N.by_len _ 0 2).trans N.eqs.2.1.symm, by
      rw [show D.w.node r.id = false from N.node.1]; exact ⟨by simp [head, n], wd_len _⟩⟩)]
    simp only [Sum.elim_inr, congrFun t, _root_.id]
    show _ ↔ ((r.st 0).d.1, (bif D.node r.id then 0 else (D.dep r.id, D.plc r.id _)) + (r.st 0).d.2) =
      ((R.h _).1.take (bif D.node r.id then 64 else 60), List.length (List.map _ _), _)
    rw [N.node.1, cond_false, cond_false]
    exact (cut60 _ _ _).trans (Eq.congr_right (congrArg _ (Prod.ext (Eq.symm ((List.length_map _).trans (by simp))) rfl)))
/-- The head of a body in format is such a head. -/
theorem head_onto {r u ys b} (s : (N.lay hR).Shows r u ys b) : ∃ d, N.head r d = (fm R D.w).hd id b.y b.rt := by
  refine ⟨Sum.elim (fun x => u (.inl x.1)) fun z => z.1.elim (hshB sy (R.h (D.w.rtc (b.y.2.1, b.rt.2.1)))) ((ys 0).getD · 0) z.2, ?_⟩
  generalize hd : Sum.elim _ _ = d
  have e : ∀ c, c ≠ 0 → c ≠ 3 → N.by' (fun x => (N.ht x).elim d _root_.id) 0 c = N.by' (u ∘ .inl) 0 c := fun c x y =>
    congrArg (fun f => byts sy (seg 0 f)) (funext fun m => by rw [Function.comp, ht, dif_pos ⟨rfl, x, y⟩, ← hd]; rfl)
  have l : (ys 0).length = D.dep id := s.len 0 (Nat.zero_le _)
  have y : (List.range (D.dep id)).map (N.sib d) = ys 0 := List.ext_getElem (by simp [l]) fun k _ hk => funext fun o => by
    simp only [List.getElem_map, List.getElem_range, sib, dif_pos (hk.trans_eq l), ← hd, Sum.elim_inr, Option.elim_some, List.getD_eq_getElem _ _ hk]
  show _ = (b.y.2.2, (b.rt.1, b.y.1, D.w.R R.h id (b.y.2.1, b.rt.2.1)), b.rt.2.2)
  rw [Wire.R, show D.w.node id = false from N.node.1, cond_false, show D.w.hb R.h _ = ((hshB sy).symm fun o => d (.inr (none, o))).1 from
    congrArg (·.1) ((hshB sy).eq_symm_apply.2 (hd ▸ rfl)), s.y, s.rt]
  simp only [head, y, pl, nu, e 1 one_ne_zero (by decide), e 2 two_ne_zero (by decide), e (_ + 4) (Nat.succ_ne_zero _) (by omega)]
  rfl
/-- Calls and conditions of a leaf's test. -/
theorem sizes (V : (N.lay hR).Ver ga) : let b := fun m => (D.fl m - 1) / 68 + 1
    Nat.card V.hl.Ca = ∑ i : Fin (R.sys.last id + 1), (b ((if i.1 = 0 then N.nI else 16) + N.nt i) + b (if i.1 = 0 then 64 + N.nO else 64) + D.dep id) +
      Nat.card N.Q * (b (16 + N.nS) + R.depth id) ∧ Nat.card V.hl.t.Cn = 1 + ((R.sys.last id + 1) * 30 + (Nat.card N.Q * 32 + Nat.card V.t.Cn)) := by
  refine ⟨?_, show Nat.card (Unit ⊕ Fin (R.sys.last id + 1) × Fin 30 ⊕ N.Q × Fin 32 ⊕ V.t.Cn) = _ by
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_unique]⟩
  show Nat.card (Σ g : (Σ _ : Fin (R.sys.last id + 1), Fin 1) ⊕ (Σ _ : Fin (R.sys.last id + 1), Fin (D.dep id + 1)) ⊕ N.Q × Fin (R.depth id + 1),
    Fin (((N.lay hR).len g - 1) / 68 + 1)) = _
  simp only [Nat.card_sigma, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, Nat.card_fin, Fin.sum_univ_succ (n := D.dep id),
    Fin.sum_univ_succ (n := R.depth id), Fin.sum_univ_one, Lay.len, Fin.cases_zero, Fin.cases_succ, sum_add_distrib, add_assoc]
  simp [bytesB, N.node, two, hs, tail, padB_eq_fast, Fast.padB, N.eqs, mul_add, add_assoc]
  rw [add_comm N.nS]; ring
end LeafFmt
variable {Yy : Type} [Fintype K] [Fintype Gk] [Fintype Yy] [DecidableEq Yy] {sg : _ ≃+ St B K (Fin 68) (Fin 4)} {k : Seal.Kp Yy}
  (hp : ∀ v, p (sg v) = sg (k.perm 3 v)) (Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par) {at' : Fin 6 → Fin 32 → ℕ}
  {nO : ℕ} (ports : ∀ s : Str, s.length = 2 * nO → ∀ j o, hshB sy (six (Z.port s) j) o = rdS sy s (at' j o)) (d0 : Data (fm R D.w)) (r0 : R.sys.Rec) (bat : Bool)
include lo hV hp ports d0 r0
/-- **Heads**: the blocks of c_1, a call a step, six names. -/
theorem heads_typed {id} (N : LeafFmt sy D R id) (hN : N.nO = nO) : let s := (D.fl (64 + N.nO) - 1) / 68 + 1 + D.dep id + 6
    Typed K k Z bat (fun y => ∃ r, y = .inr (.inl r) ∧ r.id = id)
    (fun y => ∀ r, y = .inr (.inl r) → ∃ b u ys, (N.lay hR).Shows r u ys b ∧ (framed R D.w).sys.Check r b ∧ Z.Ties r ((fm R D.w).hd r.id b.y b.rt))
    s (s * 72 + 197) := by
  intro s
  obtain ⟨g, dec, a, b, c, h⟩ := HL.type (q := (Empty.elim : Empty → MvPolynomial Empty K)) nofun hp ((tie lo hV (N.opens _ hR)
    (fun _ j o => (N.pt (at' j o)).elim N.ht .inr) (fun r => (Z.stm r.hd).f) (fun r => Z.no r.hd (grp (S := (framed R D.w).sys) r))
    (fun η => Z.port η.2.1.2.1) fun r d j o => (ports _ (hN ▸ N.by_len _ 0 2) _ _).trans ((N.pt_eq _ _).trans (by cases N.pt _ <;> rfl))).comap fun l : List _ => l.getD 0 r0) bat
  replace b : g.s = s := b.trans <| by
    show Nat.card (Σ g : Fin (D.dep id + 1) ⊕ Fin 6, Fin ((Sum.elim (Fin.cases (D.fl (64 + N.nO)) fun _ => 68) (fun _ => D.fl 64) g - 1) / 68 + 1)) = _
    simp [s, Fin.sum_univ_succ, show D.fl 64 = 68 by simp [Std.fl, Std.tl, N.eqs, padB_eq_fast, Fast.padB]]
  refine ⟨g, fun l v => (d0.1, d0.2.1, N.head (l.getD 0 r0) (dec l v)), a, b, c.trans (congrArg₂ _ (by rw [b, Nat.card_fin]; rfl)
    (show Nat.card ((Unit ⊕ Fin 30) ⊕ (Σ _ : Fin 6, Unit ⊕ Fin 15 ⊕ Unit) ⊕ Fin 2 × Fin 32) = _ by simp)), ?_⟩
  rintro _ ⟨r, rfl, rfl⟩
  refine ⟨(h [r] rfl).1, fun f => ?_⟩
  obtain ⟨b, u, ys, s, x, t⟩ := f r rfl
  obtain ⟨d, e⟩ := N.head_onto hR s
  rw [← e] at t
  exact (h [r] rfl).2 d ⟨by have := (fm R D.w).honest_head (framed_is R D.w) x; rwa [← e] at this, t⟩
variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  {M : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q} (deg : ∀ j, (M.gate j).totalDegree ≤ 4)
omit r0 in
include deg in
/-- **Full items**: a group alone (a = none) or with its approval, from layouts with hash-linear verifiers; Φ is φ. -/
theorem full_typed {id} {a : Option C.Ty} {Φ} (c : Kin (bytesB sy p D R hR) M (id :: a.toList) Φ) (pt : ℕ → (c.lay ⟨0, Nat.succ_pos _⟩).X ⊕ B)
    (hpt : ∀ r d, let s := ((c.lay ⟨0, Nat.succ_pos _⟩).port r d).1; s.length = 2 * nO ∧ ∀ m, rdS sy s m = (pt m).elim d _root_.id)
    (phi : ∀ l y, Φ l y → ∀ j, Z.pc (y ⟨0, Nat.succ_pos _⟩) = Z.pc (y j)) : let s := ∑ j, Nat.card (c.ver j).hl.Ca + 6 * ((D.fl 64 - 1) / 68 + 1)
    Typed K k Z bat (fun y => y.isLeft ∧ (recs y).map (·.id) = id :: a.toList) (fun y => ∃ b : Fin _ → _, Φ (recs y) (fun j => (b j).y) ∧
      Z.Ties ((recs y).getD 0 c.r0) ((fm R D.w).hd id (b ⟨0, Nat.succ_pos _⟩).y (b ⟨0, Nat.succ_pos _⟩).rt) ∧ ∀ j, let r := (recs y).getD j.1 c.r0
        (c.lay j).Range r ∧ (framed R D.w).sys.Check r (b j) ∧ ∃ u ys, (c.lay j).Shows r u ys (b j)) s
      (s * 72 + (∑ j, Nat.card (c.ver j).hl.t.Cn + Nat.card c.Cφ + 166)) := by
  intro s
  obtain ⟨g, dec, x, y, z, h⟩ := HL.type (q := M.gate) deg hp (tie lo hV c.all
    (fun _ j o => (pt (at' j o)).map (fun x => ⟨_, .inl (.inl x)⟩) _root_.id) (fun l => (Z.stm (l.getD 0 c.r0).hd).f)
    (fun l => Z.no (l.getD 0 c.r0).hd (grp (S := (framed R D.w).sys) (l.getD 0 c.r0))) (fun b => Z.port (b ⟨0, Nat.succ_pos _⟩).y.1)
    fun r d j o => have h := hpt (r.getD 0 c.r0) fun x => d ⟨_, .inl (.inl x)⟩
      (ports _ h.1 _ _).trans ((h.2 _).trans (by cases pt _ <;> rfl))) bat
  replace y : g.s = s := y.trans <| by
    show Nat.card (Σ g : (Σ j, (c.ver j).hl.Sg) ⊕ Fin 6, Fin ((Sum.elim (fun g => (c.ver g.1).hl.len g.2) (fun _ => D.fl 64) g - 1) / 68 + 1)) = _
    simp only [s, Nat.card_sigma, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr, Nat.card_fin, sum_const, card_fin, smul_eq_mul]
  refine ⟨g, fun l v => (c.all.body l (dec l v) ⟨0, Nat.succ_pos _⟩, c.all.body l (dec l v) (Fin.last _), d0.2.2), x, y, z.trans (congrArg₂ _
    (by rw [y, Nat.card_fin]; rfl) (show Nat.card (((Σ j, (c.ver j).hl.t.Cn) ⊕ c.Cφ) ⊕ (Σ _ : Fin 6, Unit ⊕ Fin 15 ⊕ Unit) ⊕ Fin 2 × Fin 32) = _ by
      rw [Nat.card_sum, Nat.card_sum, Nat.card_sigma]; simp)), ?_⟩
  rintro (⟨o, o'⟩ | _) ⟨l, e⟩
  swap; · cases l
  have dm := ids c.r0 e
  refine ⟨fun v w => ?_, fun ⟨b, f, t, s⟩ => ?_⟩
  · obtain ⟨⟨u, f⟩, t⟩ := (h _ dm).1 v w
    refine ⟨(u ⟨0, _⟩).2, t, Option.forall_mem_map.2 ?_⟩
    rintro o' rfl
    obtain _ | a := a
    · cases e
    exact ⟨(u (Fin.last _)).2, phi _ _ f _⟩
  · choose d u w using fun j => (s j).2.2.elim fun _ q => q.elim fun _ q => (c.ver j).onto (dm j) (s j).1 q (s j).2.1
    exact (h _ dm).2 (fun x => d x.1 x.2) ⟨⟨fun j => ⟨(s j).1, u j⟩, (funext w).symm ▸ f⟩,
      (congrArg (fun y : (bytes C).Port => Tie (Z.stm o.rc.hd).f (Z.no o.rc.hd (grp o.rc)) (Z.port y.1)) (w ⟨0, Nat.succ_pos _⟩)).mpr t⟩
omit lo hV ports r0 in
include deg in
/-- **Tops**, on the shared calls of a table. -/
theorem tops_typed {id Φ} {Ca Sc : Type} [Fintype Ca] [Fintype Sc] (c : Kin (bytesB sy p D R hR) M [id] Φ) {T : Tab B K _ _ _ Ca Sc} {ub}
    (m : T.Has ub c.all) (ex : m.Exact) (t : ∀ l y, Φ l y) {κ : Fin 8 → K} (hκ : LinearIndependent B κ) :
    Typed K k Z bat (fun y => ∃ o, y = .inr (.inr o) ∧ o.rc.id = id) (fun y => ∀ o, y = .inr (.inr o) → ∃ b u ys, (c.lay ⟨0, one_pos⟩).Range o.rc ∧
      (c.lay ⟨0, one_pos⟩).Shows o.rc u ys b ∧ (framed R D.w).sys.Check o.rc b) (Nat.card Ca) (Nat.card Ca * 141 + Nat.card Sc) := by
  obtain ⟨g, dec, x, y, z, h⟩ := Tab.Has.type (q := M.gate) deg hp m hκ bat
  refine ⟨g, fun l v => (c.all.body l (dec l v) ⟨0, one_pos⟩, d0.2), x, y, z, ?_⟩
  rintro _ ⟨o, rfl, e⟩
  have dm := ids c.r0 (l := [o.rc]) (congrArg ([·]) e)
  refine ⟨fun v w => (((h _ dm).1 v w).1 ⟨0, one_pos⟩).2, fun f => ?_⟩
  obtain ⟨b, u, ys, n, s, a⟩ := f o rfl
  have : ∀ j, (c.lay j).Range ([o.rc].getD j c.r0) ∧ ∃ d, (framed R D.w).sys.Check ([o.rc].getD j c.r0) ((c.lay j).body ([o.rc].getD j c.r0) d) := fun
    | ⟨0, _⟩ => ⟨n, ((c.ver _).onto e n s a).imp fun _ => And.left⟩
  choose n d a using this
  exact (h _ dm).2 ex (fun x => d x.1 x.2) ⟨fun j => ⟨n j, a j⟩, t _ _⟩
end Frame
end LoggedLedger
