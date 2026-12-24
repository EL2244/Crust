import Join.FourTypeKit
/-! The five tables of the kit of four types, and the solutions of its slots. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
section
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)}
theorem Frame.LeafFmt.kinds {sy : Byte × Byte ≃ B} {C : Car} {D : Std C} {R : Kit (bytes C)} {hR : R.h = hB sy p} {id} (N : LeafFmt sy D R id)
    {qn c b} (o : (N.neat hR).Ok qn c b) : (∃ i ≤ R.sys.last id, (c = (0, i, 0) ∧ 68 * b < D.fl ((if i = 0 then N.nI else 16) + N.nt i)) ∨
      (c = (1, i, 0) ∧ 68 * b < D.fl (if i = 0 then 64 + N.nO else 64)) ∨ ∃ k < D.dep id, c = (1, i, k + 1) ∧ b = 0) ∨
    ∃ q, (c = (2, qn q, 0) ∧ 68 * b < D.fl (16 + N.nS)) ∨ ∃ k < R.depth id, c = (2, qn q, k + 1) ∧ b = 0 := by
  rcases c with ⟨_ | _ | _ | _, i, _ | k⟩ <;> first | exact False.elim o | skip
  · exact .inl ⟨i, o.1, .inl ⟨rfl, o.2.2⟩⟩
  · exact absurd o.2.1 (show ¬ k + 1 < 1 by omega)
  · exact .inl ⟨i, o.1, .inr (.inl ⟨rfl, o.2.2⟩)⟩
  · exact .inl ⟨i, o.1, .inr (.inr ⟨k, o.2.1, rfl, by have : 68 * b < 68 := o.2.2; omega⟩)⟩
  · obtain ⟨⟨q, rfl⟩, o⟩ := o
    exact .inr ⟨q, .inl ⟨rfl, by simpa only [Std.fr_len, List.length_append, List.length_ofFn, seg_len] using o⟩⟩
  · obtain ⟨⟨q, rfl⟩, o, x⟩ := o
    refine .inr ⟨q, .inr ⟨k, o, rfl, ?_⟩⟩
    simp [bytesB, N.node, two, hs, tail, padB_eq_fast, Fast.padB, N.eqs] at x
    exact x
variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  {S : CompiledLine.Sys} {Y : Bytes S (blocks p)} {N : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q} {ts Φ} (k : Kin Y N ts Φ) (n : ∀ j, (k.lay j).Neat)
  (qn : ∀ j, (k.lay j).Q ↪ ℕ) (fit : ∀ j c b, (n j).Ok (qn j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c)
noncomputable def Kin.cellsP : (k.wires n).Ca ↪ Cell 31 := k.cells n qn (fun j c b => NarrowNodeRig.cel (cellP (numP j c b))) fun j j' c c' b b' o o' e => by
  obtain ⟨a1, a2, a3, a4, a5⟩ := fit _ _ _ o
  obtain ⟨b1, b2, b3, b4, b5⟩ := fit _ _ _ o'
  have x := numP_ok _ a1 _ a2 _ a3 _ a4 _ a5
  have y := numP_ok _ b1 _ b2 _ b3 _ b4 _ b5
  have z := Prod.mk.inj (x.1.symm.trans ((congrArg unP (cellP_inj (x.2.1.trans (by decide)) (y.2.1.trans (by decide)) e)).trans y.1))
  exact ⟨Fin.ext z.1, Prod.mk.inj z.2⟩
/-- The hints of column q: symbols 1-7 of word q mod 8 in call q div 8. -/
def hints : Fin 40 × Fin 7 ↪ Cell 31 × Fin 68 := ⟨fun z => (NarrowNodeRig.cel (cellP (1431 + z.1 / 8)), ⟨8 * (z.1 % 8) + 1 + z.2, by omega⟩),
  fun a b e => by
    have x := cellP_inj (by omega) (by omega) (Prod.mk.inj e).1
    have y := Fin.mk.inj (Prod.mk.inj e).2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
theorem Kin.apartP (x y) : k.cellsP n qn fit y ≠ (hints x).1 := fun e => by
  obtain ⟨a1, a2, a3, a4, a5⟩ := fit _ _ _ ((n _).fits (qn _) (b := y.1.2) (eq_of_heq (Sigma.mk.inj y.2).2)
    (by have := (k.wires n).whole y.1.1; have := y.1.2.2; show _ < k.all.len y.1.1; dsimp only at *; omega))
  have z := (numP_ok _ a1 _ a2 _ a3 _ a4 _ a5).2
  have := cellP_inj (z.1.trans (by decide)) (by omega) e
  omega
end
section
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] (T : NarrowNodeRig.Rig B K' C.K ι)
  {R : Kit C} (Y : Bytes R.sys (blocks T.P.p)) (r0 : C.Rec)
/-- No call, no test. -/
noncomputable def NarrowNodeRig.Rig.void : Tab B C.K (Fin 1640) (Fin 243) (List C.Rec) (Cell 31) Sc :=
  (((Kin.none Y (T.NN T.p1) r0).wires (·.elim0)).tab ⟨0, 0, 0, 0⟩).cells ⟨fun x => x.1.1.1.elim0, fun x => x.1.1.1.elim0⟩
theorem NarrowNodeRig.Rig.voided (c δ δ') (b0 : C.Body) : ∃ sl, ∃ s : Tabled Y [] (fun _ _ => True) (T.grid T.p1 c) T.κ.linearIndependent
    (((T.void Y r0).keep δ δ').Γ (T.grid T.p1 c) T.κ.linearIndependent) sl, s.has.Exact :=
  ((Kin.none Y (T.NN T.p1) r0).tabled (T.grid T.p1 c) T.κ.linearIndependent (·.elim0) ⟨0, 0, 0, 0⟩ (fun _ _ => iff_of_true
    (by simp [Tests.Hold, Af.ev]) ⟨nofun, nofun⟩) δ δ' b0 _).imp fun _ => Exists.imp fun _ => And.right
end
namespace NarrowNodeRig.Full
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow)
def b0 : (bytes T.car).Body := ⟨default, default, default, default, fun _ => ⟨zero 32, zero_len _⟩, default⟩
noncomputable def r0 : (bytes T.car).Rec := ⟨.four, (fun _ => (default, 0, .void), ⟨zero 32, zero_len _⟩, 0, 0), fun _ => ⟨default, 0, default, default⟩, 0⟩
noncomputable abbrev R0 := T.kit r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0
noncomputable abbrev Y0 := bytesB T.sy T.P.p T.std (T.R0 r) rfl
noncomputable def G : T.Grp (C := T.car) T.std (R := T.R0 r) rfl .grp := Rig.grp (T.isG r _ _)
noncomputable def Ap : T.App (C := T.car) T.std (R := T.R0 r) rfl T.W .app :=
  Rig.app (T.isA r _ _) T.sz T.s0 T.exQ.choose_spec.2.1 T.exQ.choose_spec.2.2.2 fun v => by
    have : ∀ x, Rig.g x ≠ 233 := by unfold Rig.g; decide +kernel
    show MvPolynomial.eval v (T.gate 233) = _
    rw [Rig.gate, Function.extend_apply' _ _ _ (not_exists.mpr this), dif_pos (by decide)]
    exact (congrArg _ T.g233).trans (by simp)
theorem okG {c b} (o : ((T.G r).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 0 c := by
  rcases (T.G r).kinds o with ⟨i, l : i ≤ 6, ⟨rfl, x : _ < T.std.fl ((if i = 0 then 56 else 16) + (Nat.rec 2048 (fun i _ => Rig.ntG i) i : ℕ))⟩ |
    ⟨rfl, x : _ < T.std.fl (if i = 0 then 64 + 128 else 64)⟩ | ⟨k, x : k < 3, rfl, rfl⟩⟩ | ⟨q, ⟨rfl, x : _ < T.std.fl (16 + 512)⟩ | ⟨k, x : k < 10, rfl, rfl⟩⟩
  iterate 2 rw [fl] at x; interval_cases i <;> exact ⟨by decide, by decide, by decide, (Nat.lt_of_mul_lt_mul_left x).trans_eq (by decide)⟩
  · simp only [nbP]; split_ifs <;> omega
  · rw [fl] at x; exact ⟨Nat.lt_succ_self 2, q.2, Nat.succ_pos _, show _ < 8 by omega⟩
  · exact ⟨Nat.lt_succ_self 2, q.2, show k + 1 < 11 by omega, one_pos⟩
theorem okA {c b} (o : ((T.Ap r).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 1 c := by
  rcases (T.Ap r).kinds o with ⟨i, l : i ≤ 2, ⟨rfl, x : _ < T.std.fl ((if i = 0 then 56 else 16) + (Nat.rec 2048 (fun i _ => Rig.ntA i) i : ℕ))⟩ |
    ⟨rfl, x : _ < T.std.fl (if i = 0 then 64 + 0 else 64)⟩ | ⟨k, x : k < 0, -⟩⟩ | ⟨⟨q, l : q < 37⟩, ⟨rfl, x : _ < T.std.fl (16 + 177)⟩ | ⟨k, x : k < 4, rfl, rfl⟩⟩
  iterate 2 rw [fl] at x; interval_cases i <;> exact ⟨by decide, by decide, by decide, (Nat.lt_of_mul_lt_mul_left x).trans_eq (by decide)⟩
  · omega
  · rw [fl] at x; simp only [nbP]; split_ifs <;> omega
  · simp only [nbP]; split_ifs <;> omega
def q1 : ∀ j, (((T.G r).one T.r0).lay j).Q ↪ ℕ | ⟨0, _⟩ => Fin.valEmbedding
def q2 : ∀ j, (((T.G r).two (T.Ap r) T.r0).lay j).Q ↪ ℕ | ⟨0, _⟩ => Fin.valEmbedding | ⟨1, _⟩ => Fin.valEmbedding
theorem fit1 : ∀ j c b, ((T.G r).neat1 T.r0 j).Ok (T.q1 r j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c
  | ⟨0, _⟩, _, _, o => ⟨two_pos, T.okG r o⟩
theorem fit2 : ∀ j c b, ((T.G r).neat2 (T.Ap r) T.r0 j).Ok (T.q2 r j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c
  | ⟨0, _⟩, _, _, o => ⟨two_pos, T.okG r o⟩ | ⟨1, _⟩, _, _, o => ⟨one_lt_two, T.okA r o⟩
noncomputable def lay : ∀ id, Lay (T.Y0 r) id
  | .four => (T.is4 r _ _).nf.lay rfl | .one => (T.is1 r _ _).nf.lay rfl | .grp => (T.G r).lay rfl | .app => (T.Ap r).lay rfl
/-- The tables of the five lists, before weights on fixed zeros. -/
noncomputable def tab : Li → Tab B K (Fin 1640) (Fin 243) (List (bytes T.car).Rec) (Cell 31) Sc
  | .void => T.void (C := bytes T.car) (T.Y0 r) T.r0
  | .four => let h := T.is4 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0; (((h.kin T.r0).wires (h.neat T.r0)).tab (h.tests T.r0)).cells (h.cells T.r0)
  | .one => let h := T.is1 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0; (((h.kin T.r0).wires (h.neat T.r0)).tab (h.tests T.r0)).cells (h.cells T.r0)
  | .grp => (((T.G r).one T.r0).wires ((T.G r).neat1 T.r0)).tabH ((T.G r).tests1 T.r0) (Kin.cellsP _ _ _ (T.fit1 r)) hints
  | .pair => (((T.G r).two (T.Ap r) T.r0).wires ((T.G r).neat2 (T.Ap r) T.r0)).tabH ((T.G r).tests2 (T.Ap r) T.r0)
      (Kin.cellsP _ _ _ (T.fit2 r)) hints
variable (δ : Li → List (bytes T.car).Rec → Sc → (Cell 31 × Fin 68 → B) →ₗ[B] K) (δ' : Li → List (bytes T.car).Rec → Fin 2 → (Cell 31 × Fin 68 → B) →ₗ[F2] K)
noncomputable def gam (li : Li) := ((T.tab r li).keep (δ li) (δ' li)).Γ (T.grid T.p1 0) T.κ.linearIndependent
theorem gam_eq (li c) : T.gam r δ δ' li = ((T.tab r li).keep (δ li) (δ' li)).Γ (T.grid T.p1 c) T.κ.linearIndependent := by
  unfold gam; generalize (T.tab r li).keep (δ li) (δ' li) = t; rfl
theorem tabled (c) (li : Li) : ∃ sl, ∃ s : Tabled (T.Y0 r) li.ts li.Φ (T.grid T.p1 c) T.κ.linearIndependent
    (T.gam r δ δ' li) sl, (∀ j, s.lay j = T.lay r li.ts[j]) ∧ s.has.Exact := by
  rw [T.gam_eq r δ δ' li c]
  cases li
  · obtain ⟨sl, s, x⟩ := T.voided (C := bytes T.car) (T.Y0 r) T.r0 c (δ .void) (δ' .void) T.b0
    exact ⟨sl, s, nofun, x⟩
  · obtain ⟨sl, s, e, x⟩ := (T.is4 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0).tabled T.r0 c (δ .four) (δ' .four) T.b0
    exact ⟨sl, s, fun | ⟨0, _⟩ => congrArg (·.lay 0) e, x⟩
  · obtain ⟨sl, s, e, x⟩ := (T.is1 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0).tabled T.r0 c (δ .one) (δ' .one) T.b0
    exact ⟨sl, s, fun | ⟨0, _⟩ => congrArg (·.lay 0) e, x⟩
  · obtain ⟨sl, s, e, x⟩ := (T.G r).tabled T.r0 c (δ .grp) (δ' .grp) T.b0 _ hints (Kin.apartP _ _ _ (T.fit1 r))
    exact ⟨sl, s, fun | ⟨0, _⟩ => congrArg (·.lay 0) e, x⟩
  · obtain ⟨sl, s, e, x⟩ := (T.G r).paired (T.Ap r) T.r0 c (δ .pair) (δ' .pair) T.b0 _ hints (Kin.apartP _ _ _ (T.fit2 r))
    exact ⟨sl, s, fun | ⟨0, _⟩ => congrArg (·.lay (0 : Fin 2)) e | ⟨1, _⟩ => congrArg (·.lay (1 : Fin 2)) e, x⟩
/-- l is a content of the list li with bodies in format that pass Check and phi. -/
def Good (li : Li) (l : List (bytes T.car).Rec) : Prop := l.map (·.id) = li.ts ∧ ∃ b : Fin li.ts.length → (bytes T.car).Body,
  (li.Φ l fun j => (b j).y) ∧ ∀ (j : Fin li.ts.length) x, l[j.1]? = some x → let L := T.lay r li.ts[j]
    L.Range x ∧ (framed (T.R0 r) T.std.w).sys.Check x (b j) ∧ ∃ u ys, L.Shows x u ys (b j)
theorem slots : ∃ sl, let R := framed (T.kit r (T.gam r δ δ') sl) T.std.w
    (∀ hd c l W y, l.map (·.id) = R.types .four hd c → ((T.n4 (T.gam r δ δ')).N hd).Eqs W (Fin.ofNat 4 c) (T.gam r δ δ' (hd.1 c).2.2 l) 0 →
      R.sys.Valid .four hd c l y fun z => ((T.n4 (T.gam r δ δ')).N hd).word W (Fin.ofNat 4 c) z.1 z.2) ∧
    (∀ hd c l W y, l.map (·.id) = R.types .one hd c → ((T.n1 (T.gam r δ δ')).N hd).Eqs W (0 : Fin 1) (T.gam r δ δ' (hd.1 c).2.2 l) 0 →
      R.sys.Valid .one hd c l y fun z => ((T.n1 (T.gam r δ δ')).N hd).word W (0 : Fin 1) z.1 z.2) ∧
    (∀ (li : Fin 4 → Li) (l : Fin 4 → _), (∀ c, T.Good r (li c) (l c)) → ∃ W, (∀ i j k, ¬ Rig.Used i → W ((i, j), k) = 0) ∧
      ∀ c, (rebase (T.NN T.p1) T.A.1).Eqs W c (T.gam r δ δ' (li c) (l c)) 0) ∧
    ∀ li l, T.Good r li l → ∃ W, (∀ i j k, ¬ Rig.Used1 i → W ((i, j), k) = 0) ∧ (rebase (T.M1 T.co1) T.A.1).Eqs W (0 : Fin 1) (T.gam r δ δ' li l) 0 := by
  choose s4 s e x using T.tabled r δ δ'
  choose s1 t e' x' using fun li => T.move T.co1 (s 0 li) T.b0
  have o1 : (T.M1 T.co1).OK := {T.N1ok with}
  let sl := fun (id : Ty) li (c : Fin 8) => match id with | .four => s4 (Fin.ofNat 4 c) li | _ => s1 li
  have a4 := fun hd c => census' (R' := framed (T.kit r (T.gam r δ δ') sl) T.std.w) (id := .four) (hd := hd) (c := c) (wd := fun Ω z => Ω z.1 z.2)
    (N := T.NN T.p1) T.A (s (Fin.ofNat 4 c) (hd.1 c).2.2) (T.NNok _) rfl (T.fixed _ _).1 (T.fixed _ _).2 (fun _ => rfl) (fun _ _ => T.same r _ _) rfl
    (fun _ _ _ => rfl) fun _ _ _ => id
  have a1 := fun hd c => census' (R' := framed (T.kit r (T.gam r δ δ') sl) T.std.w) (id := .one) (hd := hd) (c := c) (wd := fun Ω z => Ω z.1 z.2)
    (N := T.M1 T.co1) T.A (t (hd.1 c).2.2) o1 rfl (T.fixed1 _).1 (T.fixed1 _).2 (fun _ => rfl) (fun _ _ => T.same r _ _) rfl
    (fun _ _ _ => rfl) fun _ _ _ => id
  refine ⟨sl, a4, a1, fun li l g => ?_, fun li l ⟨a, b, f, g⟩ => ?_⟩
  · choose W0 w using fun c => (g c).2.elim fun b f => (s c _).complete (T.NNok _) rfl (T.fixed _ c).1 (T.fixed _ c).2 (fun _ => rfl) (g c).1
      (x c _) b f.1 fun j => (e c _ j).symm ▸ f.2 j
    refine ⟨_, fun i j k n => ?_, fun c => solved (C := T.car) (N := T.NN T.p1) T.A (w c _ fun x => Rig.rows_inj.extend_apply (fun z => W0 z.1 z.2) 0 (c, x))⟩
    exact (congrArg _ (Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n ((congrArg (Rig.Used ·.1.1) e).mp (Rig.used z)))).trans (Matrix.mulVec_zero _)
  · obtain ⟨W0, w⟩ := (t li).complete o1 rfl (T.fixed1 _).1 (T.fixed1 _).2 (fun _ => rfl) a (x' _ (x 0 li)) b f fun j =>
      ((congrFun (e' li) j).trans (e 0 li j)).symm ▸ g j
    refine ⟨_, fun i j k n => ?_, solved (C := T.car) (N := T.M1 T.co1) T.A (w _ ((T.grid1 T.co1).pr.injective.extend_apply W0 0))⟩
    exact (congrArg _ (Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n ((congrArg (Rig.Used1 ·.1.1) e).mp (Rig.used1 z)))).trans (Matrix.mulVec_zero _)
end NarrowNodeRig.Full
end LoggedLedger
