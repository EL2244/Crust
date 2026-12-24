import Join.KeccakGates
/-! The grid of the format: equations packed on a basis, constants at one cell, hints in the wide row and read on its copy rows. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.NodeRounds.Fits
theorem packs0 {F K U : Type} [Field F] [Field K] [Algebra F K] [Fintype U] {κ : U → K} (h : LinearIndependent F κ) {x : U → F}
    (e : ∑ u, κ u * algebraMap F K (x u) = 0) : ∀ u, x u = 0 :=
  Fintype.linearIndependent_iff.mp h x (by simpa only [Algebra.smul_def, mul_comm] using e)
variable {B K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  {S : Sys F2 B K J I A1 A2 T2 E σ Q} {Rt Cp H Rr Ep : Type} [Fintype Rt] [Fintype Cp] [Fintype H] [Fintype Rr] [Fintype Ep]
  {p : St B K Rt Cp → St B K Rt Cp} {hw : H → Rt → K}
noncomputable def hval (h : Holds S p hw Rr Ep) (w : Rr → Fin S.k → F2) (e : Ep) : K := ∑ r, S.form (h.gp e r) (h.upw e r) (up (w r))
/-- Equation e' is the sum of the equations mem e' u under weights ω. -/
noncomputable def packH (h : Holds S p hw Rr Ep) {Ep' U : Type} [Fintype U] (ω : Ep' → U → K) (mem : Ep' → U → Option Ep)
    (inj : ∀ w, (∀ e', ∑ u, ω e' u * (mem e' u).elim 0 (hval h w) = 0) → ∀ e, hval h w e = 0) : Holds S p hw Rr Ep' :=
  have v : ∀ (w : Rr → Fin S.k → F2) e', ∑ r, S.form (∑ u, ω e' u • (mem e' u).elim 0 (h.gp · r)) (∑ u, ω e' u • (mem e' u).elim 0 (h.upw · r))
      (up (w r)) = ∑ u, ω e' u * (mem e' u).elim 0 (hval h w) := fun w e' => by
    simp only [Sys.form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    simp only [sum_comm (s := (univ : Finset U)) (t := (univ : Finset (Fin _))) |>.symm, ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    cases mem e' u <;> simp [hval, Sys.form, mul_sum, mul_add, mul_assoc]
  { h with
    gp := fun e' r => ∑ u, ω e' u • (mem e' u).elim 0 (h.gp · r)
    upw := fun e' r => ∑ u, ω e' u • (mem e' u).elim 0 (h.upw · r)
    sound := fun w a => h.sound w (inj w fun e' => (v w e').symm.trans (a e'))
    complete := fun z => (h.complete z).imp fun w a => ⟨fun e' => (v w e').trans (sum_eq_zero fun u _ => by
      cases mem e' u; exacts [mul_zero _, mul_eq_zero_of_right _ (a.1 _)]), a.2⟩ }
section
variable {ι : Type} [Fintype ι] (P : Kec B K ι (Fin 68) (Fin 4) S.k) (g : Option (Bool × (Fin 68 ⊕ Fin 4)) → Fin S.m)
  (hg : ∀ x, S.gate (g x) = P.gate x) (β κ : Fin 8 → K)
/-- Four phase equations; three junctions of 13 packs: eight of 8 symbols, lane 16, four of the capacity. -/
abbrev Ep2 := Fin 4 ⊕ Fin 3 × (Fin 9 ⊕ Fin 4)
def mem2 : Ep2 → Fin 8 → Option ((Fin 4 × Fin 4) ⊕ Fin 3 × (Fin 68 ⊕ Fin 4))
  | .inl o, u => if h : u.1 < 4 then some (.inl (o, ⟨u, h⟩)) else none
  | .inr (o, .inl k), u => if h : 8 * k.1 + u < 68 then some (.inr (o, .inl ⟨_, h⟩)) else none
  | .inr (o, .inr c), u => if u = 0 then some (.inr (o, .inr c)) else none
noncomputable def Kec.packed (hβ : LinearIndependent F2 β) (hκ : LinearIndependent B κ) :=
  packH (P.holds g hg) (Sum.elim (fun _ => β) fun z => z.2.elim (fun _ => κ) fun _ => 1) mem2 fun w a => by
    have f : ∀ o o', hval (P.holds g hg) w (.inl (o, o')) = algebraMap F2 K (w o (P.ρ (.inr (.inl o'))) - if o = o' then 1 else 0) :=
      fun o o' => by
      simp only [hval, Kec.holds, Sys.form, Kec.gp, Kec.upw, Pi.single_apply, ite_apply, Pi.zero_apply, ite_mul, zero_mul,
        sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, hg, Kec.gate, map_one, mul_one, one_mul, up]
      split_ifs
      exacts [by rw [map_sub, map_one, neg_add_eq_sub], by rw [sub_zero, zero_add]]
    have j : ∀ o z, ∃ b, hval (P.holds g hg) w (.inr (o, .inl z)) = algebraMap B K b := fun o z => by
      simp only [hval, Kec.holds, Sys.form, Kec.gp, Kec.upw, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_apply,
        Pi.zero_apply, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, hg, one_mul, add_zero, Kec.ev_gate]
      exact ⟨_, (map_sub _ _ _).symm⟩
    choose b hb using j
    rintro (⟨o, o'⟩ | ⟨o, z | c⟩)
    · have := packs0 hβ (x := fun u => if h : u.1 < 4 then w o (P.ρ (.inr (.inl ⟨u, h⟩))) - if o = ⟨u, h⟩ then 1 else 0 else 0)
        ((sum_congr rfl fun u _ => by by_cases h : u.1 < 4 <;> simp only [mem2, h, dite_true, dite_false, Option.elim, f, map_zero,
          Sum.elim_inl]).trans (a (.inl o))) (o'.castLE (by omega))
      rw [dif_pos (by simp)] at this
      rw [f]; exact (congrArg _ this).trans (map_zero _)
    · have := packs0 hκ (x := fun u => if h : 8 * (z.1 / 8) + u < 68 then b o ⟨_, h⟩ else 0)
        ((sum_congr rfl fun u _ => by by_cases h : 8 * (z.1 / 8) + u < 68 <;> simp only [mem2, h, dite_true, dite_false, Option.elim, hb,
          map_zero, Sum.elim_inl, Sum.elim_inr]).trans (a (.inr (o, .inl ⟨z / 8, by omega⟩)))) ⟨z % 8, by omega⟩
      simp only [Nat.div_add_mod, z.2, dite_true] at this
      rw [hb]; exact (congrArg _ this).trans (map_zero _)
    · simpa [mem2, Fin.sum_univ_succ] using a (.inr (o, .inr c))
end

variable (Ca Bf Cn : Type) (h : Holds S p hw Rr Ep) in
/-- Cells hold the rows of calls, one wide row and its bit rows (copies); the entries hn of the wide row, read by no gate, are hints. -/
structure Grid (c : Fin S.cb) (JK : Type) where
  βK : Module.Basis JK F2 K
  pc : (Ca × Rr) ⊕ Option JK ↪ A1 × A2
  pr : (Ca × Rr) ⊕ JK ↪ I × J
  hn : Bf × Fin (Module.finrank F2 B) ↪ Fin S.k
  unread : ∀ j v v', (∀ n, (¬ ∃ z, hn z = n) → v n = v' n) → gates S j v = gates S j v'
  pe : (Ca × Ep) ⊕ (Ca × Cp) ⊕ Fin S.k ⊕ Cn ↪ E
  x0 : Ca
  ub : Cn → Bf → K
  rd : Ca → (T2 → K) → St B K Rt Cp × F2
  rd_eq : ∀ x (r : A2 → Fin S.k → K) w, r (pc (.inl (x, h.r0))).2 = up w → rd x (fun t => ∑ b, ∑ n, S.pk c b n t * r b n) = h.inp w
namespace Grid
variable {Ca Bf Cn : Type} [Fintype Ca] [Fintype Bf] [Fintype Cn] {h : Holds S p hw Rr Ep} {c : Fin S.cb} {JK : Type} [Fintype JK]
  (L : Grid Ca Bf Cn h c JK) (prev : Ca → Option Ca) (cf : Coef S Rt H Ca Bf Unit Cn)
abbrev sh : Shape S Ca Bf Unit Cn := ⟨prev, L.x0, L.ub, 0⟩
/-- Cells that hold no row of their own (the other lanes of the last column) show the wide row. -/
noncomputable def co (a : A1) (b : A2) : I × J → K := Function.extend L.pc (Sum.elim (fun x => Pi.single (L.pr (.inl x)) 1)
  fun o => o.elim (∑ j, Pi.single (L.pr (.inr j)) (L.βK j)) fun j => Pi.single (L.pr (.inr j)) 1)
  (fun _ => ∑ j, Pi.single (L.pr (.inr j)) (L.βK j)) (a, b)
noncomputable def at' {n : ℕ} (ce : (Ca × Rr) ⊕ Option JK) (j : Fin n) : A1 × A2 → Fin n → K := Pi.single (L.pc ce) (Pi.single j 1)
/-- A gate at a cell; the gate 1 is weighed at one cell only. -/
noncomputable def ga (ce : (Ca × Rr) ⊕ Option JK) (j : Fin S.m) := L.at' (if j = h.one then .inl (L.x0, h.r0) else ce) j
noncomputable def out (x : Ca) (z : Rt ⊕ Cp) := L.ga (.inl (x, (h.go z).1)) (h.go z).2
noncomputable def dif (x : Ca) (z : Rt ⊕ Cp) := L.ga (.inl (x, (h.gi z).1)) (h.gi z).2 - (prev x).elim 0 (L.out · z)
noncomputable def gA (a : Aff K Ca Rt H) : A1 × A2 → Fin S.m → K :=
  ∑ v, a.1 v • (if v.2.1 then L.out v.1 (.inl v.2.2) else L.dif prev v.1 (.inl v.2.2)) +
  ∑ z, a.2.1 z • L.ga (.inl (z.1, h.r0)) (h.gd z.2) + a.2.2 • L.ga (.inr none) h.one
noncomputable def uB (u : Bf → K) : A1 × A2 → Fin S.k → K :=
  ∑ φ, u φ • ∑ i : Fin _, ∑ j, L.βK j ^ 2 ^ i.1 • L.at' (.inr (some j)) (L.hn (φ, i))
/-- What entry n of the wide row is tied to. -/
noncomputable def src : Fin S.k → Aff K Ca Rt H := Function.extend L.hn (Ya cf) (cf.va ())
/-- One U for all lists. -/
noncomputable def U (e : E) (a : A1) (b : A2) : Fin S.k → K := Function.extend L.pe (Sum.elim
  (fun z => ∑ r, ∑ n, h.upw z.2 r n • L.at' (.inl (z.1, r)) n) (Sum.elim 0 (Sum.elim (fun n => -L.at' (.inr none) n)
    fun e => L.uB (L.ub e)))) 0 e (a, b)
noncomputable def Γ (e : E) (a : A1) (b : A2) : Fin S.m → K := Function.extend L.pe (Sum.elim
  (fun z => ∑ r, ∑ j, h.gp z.2 r j • L.ga (.inl (z.1, r)) j) (Sum.elim (fun z => L.dif prev z.1 (.inr z.2)) (Sum.elim
    (fun n => L.gA prev (L.src cf n)) fun e => L.gA prev (cf.ca e) + ∑ j, cf.g e () j • L.ga (.inr none) j))) 0 e (a, b)
/-- Blocks, read from the word. -/
noncomputable def parse (Ω : A1 → T2 → K) (x : Ca) : Rt → B :=
  let z := fun x => (L.rd x (Ω (L.pc (.inl (x, h.r0))).1)).1
  (z x).1 - (prev x).elim 0 fun x' => (p (z x')).1
theorem lin_at {n : ℕ} (t) (ce) (j : Fin n) : lin t (L.at' ce j) = t (L.pc ce) j := by
  simp [lin, at', Pi.single_apply, ite_apply]
variable (W : S.Rows)
noncomputable def z (x : Ca) := h.inp (W (L.pr (.inl (x, h.r0))))
noncomputable def bl (x : Ca) : Rt → B := (L.z W x).1.1 - (prev x).elim 0 fun x' => (p (L.z W x').1).1
noncomputable def wide (n : Fin S.k) : K := ∑ j, L.βK j * up (W (L.pr (.inr j))) n
variable (hco : S.co c = L.co)
include hco
theorem cells : (∀ x, S.cell W c (L.pc (.inl x)).1 (L.pc (.inl x)).2 = up (W (L.pr (.inl x)))) ∧
    S.cell W c (L.pc (.inr none)).1 (L.pc (.inr none)).2 = L.wide W ∧
    ∀ s, S.cell W c (L.pc (.inr (some s))).1 (L.pc (.inr (some s))).2 = up (W (L.pr (.inr s))) := by
  refine ⟨fun x => ?_, ?_, fun s => ?_⟩ <;> funext n <;>
    simp only [Sys.cell, hco, co, Prod.mk.eta, L.pc.injective.extend_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, sum_mul,
      Option.elim]
  · simp [Pi.single_apply, up]
  · rw [sum_comm]; simp [Pi.single_apply, up, wide]
  · simp [Pi.single_apply, up]
theorem parse_word : L.parse prev (S.word W c) = L.bl prev W := by
  have : ∀ x, L.rd x (S.word W c (L.pc (.inl (x, h.r0))).1) = L.z W x := fun x =>
    L.rd_eq x (S.cell W c _) _ ((L.cells W hco).1 _)
  funext x; simp only [parse, this]; rfl
theorem eqs_iff (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (hU : S.U c = L.U) :
    let st := fun x => (L.z W x).1; let sel := fun x => (L.z W x).2
    S.Eqs W c (L.Γ prev cf) 0 ↔ (∀ x e, hval h (fun r => W (L.pr (.inl (x, r)))) e = 0) ∧ Runs p (L.sh prev) (L.bl prev W) st ∧
      (∀ n, aff p hw (L.bl prev W) st sel (L.src cf n) = L.wide W n) ∧ Test p hw (L.sh prev) cf (L.bl prev W) st sel 0 := by
  intro st sel
  obtain ⟨c1, c2, c3⟩ := L.cells W hco
  set lG := lin fun z j => MvPolynomial.eval (S.cell W c z.1 z.2) (S.gate j) with hG
  set lU := lin fun z => S.cell W c z.1 z.2 with hU'
  have fm : ∀ (G : A1 × A2 → Fin S.m → K) (U : A1 × A2 → Fin S.k → K),
      ∑ a, ∑ b, S.form (G (a, b)) (U (a, b)) (S.cell W c a b) = lG G + lU U := fun G U => by
    simp only [hG, hU', lin, Sys.form, sum_add_distrib, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk]
  have ex : ∀ {q : Type} (pe : q ↪ E) G U, (∀ e, lG (Function.extend pe G 0 e) + lU (Function.extend pe U 0 e) = 0) ↔
      ∀ e, lG (G e) + lU (U e) = 0 := fun pe G U => ⟨fun a e => by
    simpa only [pe.injective.extend_apply] using a (pe e), fun a e => by
    by_cases m : ∃ x, pe x = e
    · obtain ⟨x, rfl⟩ := m; simpa only [pe.injective.extend_apply] using a x
    · simp only [Function.extend_apply' _ _ _ m, Pi.zero_apply, map_zero, add_zero]⟩
  have lg : ∀ ce j, lG (L.ga ce j) = MvPolynomial.eval (S.cell W c (L.pc ce).1 (L.pc ce).2) (S.gate j) := fun ce j => by
    rw [ga, hG, lin_at]; split_ifs with e
    exacts [by rw [e, h.one_eq, map_one, map_one], rfl]
  simp only [Sys.Eqs, hU, Γ, U, fm, Pi.zero_apply, ex, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  refine (and_congr_left' (forall₂_congr fun x e => ?_)).trans (and_congr_right fun cl => ?_)
  · simp only [map_sum, map_smul, lg, hU', lin_at, c1, smul_eq_mul, Sys.form, sum_add_distrib, hval]
  have s := fun x => h.sound _ (cl x)
  have o : ∀ x v, lG (L.out x v) = (p (st x)).get v := fun x v => by rw [out, lg, c1]; exact ((s x).1 v).2
  have d : ∀ x v, lG (L.dif prev x v) = (st x - (prev x).elim 0 fun x' => p (st x')).get v := fun x v => by
    rw [dif, map_sub, lg, c1, ((s x).1 v).1]
    cases prev x <;> cases v <;> simp [o, St.get, st, z]
  have a : ∀ a, lG (L.gA prev a) = aff p hw (L.bl prev W) st sel a := fun a => by
    simp only [gA, map_add, map_sum, map_smul, smul_eq_mul, apply_ite lG, o, d, aff]
    simp only [lg, c1, (s _).2, h.one_eq, map_one, mul_one]
    refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun v _ => congrArg _ ?_) rfl) rfl
    unfold sym bl; split_ifs
    · rfl
    · cases prev v.1 <;> rfl
  refine and_congr (forall_congr' fun x => ?_) ((and_congr_left' (forall_congr' fun n => ?_)).trans (and_congr_right fun hv => ?_))
  · simp only [d, Pi.zero_apply, map_zero, add_zero, St.get, Sum.elim_inr, Prod.ext_iff, bl, funext_iff (f := (st x).2)]
    cases prev x <;> simp [st, sub_eq_zero]
  · rw [a, map_neg, hU', lin_at, c2, add_neg_eq_zero]
  have b : ∀ v, lU (L.uB v) = ∑ φ, v φ * bits p cf (L.bl prev W) st φ := fun v => by
    simp only [uB, map_sum, map_smul, smul_eq_mul, ← bits_eq (hw := hw) cf ok tr _ _ sel]
    refine sum_congr rfl fun φ _ => congrArg _ (sum_congr rfl fun i _ => ?_)
    obtain ⟨f, hf, hb⟩ := frob (K := K) i
    have := hv (L.hn (φ, i))
    rw [src, L.hn.injective.extend_apply] at this
    simp only [this, hU', lin_at, c3, wide, ← hf, map_sum, map_mul, up, hb]
  refine forall_congr' fun e => ?_
  have v : ∀ j, MvPolynomial.eval (L.wide W) (S.gate j) = MvPolynomial.eval (vec p hw (L.sh prev) cf (L.bl prev W) st sel ()) (S.gate j) :=
    fun j => L.unread j _ _ fun n m => by rw [← hv, src, Function.extend_apply' _ _ _ m]; simp [vec]
  rw [map_add, a, b, map_sum, add_right_comm, Fintype.sum_unique (ι := Unit),
    sum_congr rfl fun j _ => (map_smul lG _ _).trans (congrArg _ ((lg _ j).trans (c2 ▸ v j)))]
  rfl
omit W in
/-- Closure on this grid. -/
theorem closure (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (hU : S.U c = L.U) :
    (∀ W, S.Eqs W c (L.Γ prev cf) 0 → let bl := L.parse prev (S.word W c)
      ∃ st sel, Runs p (L.sh prev) bl st ∧ Test p hw (L.sh prev) cf bl st sel 0) ∧
    ∀ bl st sel, Runs p (L.sh prev) bl st → Test p hw (L.sh prev) cf bl st sel 0 → ∃ W0 : _ → Fin S.k → F2, ∀ W,
      (∀ x, W (L.pr x) = W0 x) → S.Eqs W c (L.Γ prev cf) 0 ∧ L.parse prev (S.word W c) = bl := by
  refine ⟨fun W e => ?_, fun bl st sel r t => ?_⟩
  · obtain ⟨-, r, -, t⟩ := (L.eqs_iff prev cf W hco ok tr hU).mp e
    rw [L.parse_word prev W hco]; exact ⟨_, _, r, t⟩
  choose w w1 w2 using fun x => h.complete (st x, sel x)
  refine ⟨Sum.elim (fun x => w x.1 x.2) fun j n => L.βK.repr (aff p hw bl st sel (L.src cf n)) j, fun W hW => ?_⟩
  have hz : ∀ x, L.z W x = (st x, sel x) := fun x => by rw [z, hW]; exact w2 x
  have hb : L.bl prev W = bl := funext fun x => by
    simp only [Grid.bl, hz]; rw [r x]; dsimp only; cases prev x <;> simp
  refine ⟨(L.eqs_iff prev cf W hco ok tr hU).mpr ?_, by rw [L.parse_word prev W hco, hb]⟩
  simp only [hb, hz]
  refine ⟨fun x e => by simpa only [hval, hW, Sum.elim_inl] using w1 x e, r, fun n => ?_, t⟩
  simpa only [wide, hW, up, Sum.elim_inr] using
    (L.βK.sum_repr _).symm.trans (sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm])
end Grid
end LoggedLedger
