import Join.WideFourSlotNode
/-! A slot over a four-slot node: verifier, scalars, cells. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι]
theorem apart {τ : C.K} (h : ∀ x, algebraMap K' C.K x ≠ τ) {a : K'} {b : B} (e : algebraMap K' C.K a + τ * algebraMap B C.K b = 0) :
    algebraMap K' C.K a = 0 ∧ algebraMap B C.K b = 0 := by
  have : algebraMap B C.K b = 0 := by_contra fun n => h (-a / algebraMap B K' b) (by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, map_neg, div_eq_iff n]; linear_combination -e)
  exact ⟨by simpa only [this, mul_zero, add_zero] using e, this⟩
section
variable {k1 k2 : ℕ} {Y : Eight C F2 B K' k1 k2} {V : Type} [Fintype V] (e : Y.Enc V) (nv : C.Rec → Fin Y.N0.cb → C.K) (τ : C.K)
/-- The two tests of a column share one equation. -/
noncomputable def lin2 (r : C.Rec) : (Fin Y.N0.cb × Fin 4) ⊕ Fin 4 ⊕ Y.P.Q' → Af B C.K V := let a := e.lin nv r
  Sum.elim (a ∘ .inl) (Sum.elim (a ∘ .inr ∘ .inl) fun q => ((a (.inr (.inr (q, false)))).1 + τ • (a (.inr (.inr (q, true)))).1, 0))
theorem lin2_iff (h : ∀ x, algebraMap K' C.K x ≠ τ) (r s) : (∀ x, (lin2 e nv τ r x).ev s = 0) ↔ ∀ x, (e.lin nv r x).ev s = 0 := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rintro (x | x | ⟨q, _ | _⟩)
    exacts [a (.inl x), a (.inr (.inl x)), (add_zero _).trans (apart h ((add_zero _).symm.trans (a (.inr (.inr q))))).1,
      (add_zero _).trans (apart h ((add_zero _).symm.trans (a (.inr (.inr q))))).2]
  · rintro (x | x | q)
    exacts [a (.inl x), a (.inr (.inl x)), (add_zero _).trans ((congrArg₂ (· + τ * ·) ((add_zero _).symm.trans (a (.inr (.inr (q, false)))))
      ((add_zero _).symm.trans (a (.inr (.inr (q, true)))))).trans (by simp))]
end
/-- Columns q, block b at (q, b); the rest in the free cells, rising. -/
def cell4 (n : ℕ) : ℕ × ℕ := if n < 544 then (n / 17, n % 17) else if n < 1088 then (32 + n % 32, n / 32 - 17) else (n % 64, n / 64)
def cel (z : ℕ × ℕ) : Cell 35 := (.ofNat _ z.1, .ofNat _ z.2)
theorem cel_inj {a b : ℕ × ℕ} (x : a.1 < 64 ∧ a.2 < 35) (y : b.1 < 64 ∧ b.2 < 35) (e : cel a = cel b) : a = b := by
  simp only [cel, Prod.ext_iff, Fin.ext_iff, Fin.val_ofNat] at e ⊢; omega
theorem cell4_inj {a b} (x : a < 2240) (y : b < 2240) (e : cel (cell4 a) = cel (cell4 b)) : a = b := by
  have k : ∀ a < 2240, (cell4 a).1 < 64 ∧ (cell4 a).2 < 35 := fun a _ => by unfold cell4; split_ifs <;> dsimp only <;> omega
  replace e := cel_inj (k a x) (k b y) e
  unfold cell4 at e; split_ifs at e <;> simp only [Prod.ext_iff] at e <;> omega
/-- 2,069 calls: 544 of columns, 320 of paths, 1,141 of the one string, 64 root steps. -/
def num4 : ℕ × ℕ × ℕ → ℕ → ℕ
  | (2, q, 0), b => 17 * q + b
  | (2, q, k + 1), _ => 544 + 10 * q + k
  | (_, _, 0), b => 864 + b
  | (_, i, k + 1), _ => 2005 + 8 * i + k
/-- s65, s(64 + 5c + 0, 2, 3, 4), s104-107, lq, s62, s63. -/
def sc4 : Unit ⊕ ((Fin 4 × Fin 4) ⊕ Fin 4 ⊕ Fin 32) ⊕ Bool ↪ Sc where
  toFun := Sum.elim (fun _ => (none, some 65)) (Sum.elim (Sum.elim (fun z => (none, some (.ofNat _ (64 + 5 * z.1 + ![0, 2, 3, 4] z.2))))
    (Sum.elim (fun i => (none, some (.ofNat _ (104 + i)))) fun q => (some (q.castAdd 32), none))) fun b => (none, some (cond b 63 62)))
  inj' := by decide +kernel
theorem sc4_63 : ∀ e, sc4 e = (none, some 63) ↔ e = .inr (.inr true) := by decide +kernel
namespace Rig
variable (T : Rig B K' C.K ι) (ch : C.Chal → T.Ch) (sl : C.Sl → Fin 4) (ev : C.Cl → C.K) (ls : Fin 4 → C.Sl) (D : Std C)
  (R : Kit (bytes C)) (id : C.Ty)
/-- Type id of R checks as the four-slot node in the format D. -/
structure IsFour : Prop where
  h : R.h = hB T.sy T.P.p
  last : R.sys.last id = 7 ∧ R.depth id = 10
  pos : R.sys.pos id = (T.node ch sl ev 0).pos
  cap : R.cap id = T.cap
  fmt : D.node id = true ∧ D.cgap id = 0 ∧ D.lO id = 0 ∧ D.lI id = 0 ∧ D.lS id = 2 * (68 * 17 - 4) ∧ D.lC id = 2 * (68 * 32 - 4) ∧
    ∀ i, D.gap id i = 0 ∧ D.mid id i = tail 19 [] ∧ D.lM id i = 2 * (68 * nb4 (i + 1) - 4)
  acc : ∀ r b, r.id = id → ((framed R D.w).sys.Accepts r b b.col ↔ (D.w.Shape id r.hd none (b.τ 7) ∧ T.Zs (b.τ 7)) ∧
    ∀ c, (T.node ch sl ev 0).acc r.hd b.col c (R.dn (r.nv (ls c))) (b.τ 7) (r.past 7) (r.st 7).ρ)
noncomputable def en (r : (bytes C).Rec) : Fin 32 → ℕ := T.d4.en (ch (r.st 7).ρ).2.2.2.2
variable {T ch sl ev ls D R id} (h : T.IsFour ch sl ev ls D R id)
namespace IsFour
noncomputable abbrev nf : NodeFmt T.sy D R id where
  nb := nb4
  cb := 17
  z := z4
  zc m := 1136 ≤ back 17 m
  pos := ⟨by decide, fun i => by unfold nb4; split <;> decide⟩
  node := h.fmt.1
  eqs := h.fmt.2
  Q := Fin 32
  en := T.en ch
  en_inj _ _ := T.d4.en_inj _
  en_pos r p e := by
    rw [Sys.rpos, e, h.pos, h.last.1]; simp only [Eight.pos, mem_image, mem_univ, true_and, Equiv.symm_apply_apply, en, Drw.en]
  top q o := ⟨⟨spot 32 (32 * (q / 1024 % 64) + o), by unfold spot; show _ < 68 * 32 - 4; split_ifs <;> omega⟩, fun x =>
    x.elim (fun x : 2048 ≤ back 32 (spot 32 _) => by rw [(back_spot (by omega)).2] at x; omega) fun x => nomatch x.1⟩
  cap rt r q o := by
    have : T.en ch r q / 1024 < 64 := Nat.div_lt_of_lt_mul (Fin.is_lt _)
    rw [h.cap]; simp only [Nat.mod_eq_of_lt this]; exact rd_byts _ _ _
abbrev V := h.nf.X ⊕ Fin 32 × Dat (68 * 17 - 4) fun m => 1136 ≤ back 17 m
noncomputable def txL (i : Fin 8) : (Option h.V → B) →ₗ[B] ℕ → B :=
  LinearMap.funLeft B B (spot (nb4 i)) ∘ₗ segL fun m => some (.inl ⟨⟨i, h.last.1 ▸ i.2⟩, m⟩)
noncomputable def φ : (h.V → B) →ₗ[B] Option h.V → B := LinearMap.pi fun o => o.elim 0 fun v => LinearMap.proj v
noncomputable def enc : (T.node ch sl ev 0).Enc (Option h.V) where
  g := pb (nov _) T.κ' 0 (3975 + 1) ∘ₗ h.txL 1
  P i c := T.mP i c ∘ₗ h.txL (i.castAdd 4 + 2)
  Jw := pb (nov _) T.κ 0 (12 + 1) ∘ₗ h.txL 5
  v n := .proj n ∘ₗ T.vL 0 ∘ₗ h.txL 6
  g' := pb (nov _) (fun _ : Fin 1 => 1) 0 (3535 + 1) ∘ₗ LinearMap.funLeft B B zi ∘ₗ h.txL 7
  col q i := if x : 68 * i.1.1 + i.2.1 < 68 * 17 - 4 ∧ ¬ 1136 ≤ back 17 (68 * i.1.1 + i.2.1) then some (.inr (q, ⟨⟨_, x.1⟩, x.2⟩)) else none
  dg _ := ⟨(ClaimLayer.deg_lt_iff _ _).mpr (.inr ((pb_nov _ _ 3975 _).trans_lt (show 3975 < 2 * 1640 + 696 by norm_num))),
    (pb_nov _ _ 3535 _).trans (show 3535 ≤ 2 * 1640 - 1 + (2 * (128 + 1) - 1) by norm_num)⟩
  dP _ _ := ⟨pb_nov _ _ _ _, (pb_nov _ _ _ _).trans (by simp), pb_deg _ _ (fun i l => (natDegree_X_pow_le i).trans (Nat.le_of_lt_succ l)) _⟩
  dE _ := ⟨pb_deg _ _ (fun i _ => (Lagrange.natDegree_basis T.N0ok.i1.injOn (mem_univ _)).trans_le (by simp)) _,
    (pb_nov _ _ _ _).trans (by simp), pb_nov _ _ _ _, pb_nov _ _ _ _⟩
theorem reads {r u ys b} (s : (h.nf.lay h.h).Shows r u ys b) : h.enc.Reads r (h.φ u) b ∧ T.Zs (b.τ 7) := by
  have k : ∀ i : Fin 8, rdS T.sy (byts T.sy (h.nf.sg 0 (u ∘ .inl) i)) = segL (fun m => some (.inl ⟨⟨i, h.last.1 ▸ i.2⟩, m⟩)) (h.φ u) :=
    fun i => (congrArg (fun l => rdS T.sy (byts T.sy l)) (dif_pos _)).trans
      (rd_seg T.sy (h.φ u) fun m => some (.inl ⟨⟨i, h.last.1 ▸ i.2⟩, m⟩))
  have m : ∀ i : Fin 7, rdS T.sy (b.m (i + 1)).1.1 = _ := fun i =>
    (congrArg (fun m : (bytes C).Msg => rdS T.sy m.1.1) (s.m i (i.2.trans_eq h.last.1.symm))).trans (k i.succ)
  have t : ∀ i : Fin 7, T.tx (i + 1) (b.m (i + 1)) = h.txL i.succ (h.φ u) := fun i => congrArg (· ∘ _) (m i)
  have z : ∀ i : Fin 7, ∀ n, z4 (i + 1) n → rdS T.sy (b.m (i + 1)).1.1 n = 0 := fun i n x => by
    rw [m, segL, LinearMap.pi_apply, dif_neg fun y => y.2 x]; rfl
  refine ⟨⟨congrArg _ (t 0), fun c => ⟨congrArg _ (t 1), congrArg _ (t 2), congrArg _ (t 3), congrArg _ (t 4)⟩, congrArg _ (t 4),
    congrArg (T.vL 0) (t 5), congrArg (fun x => pb _ _ _ _ (x ∘ zi)) (t 6), fun q i => ?_⟩,
    ⟨⟨⟨⟨⟨⟨fun n x => ?_, z 0⟩, z 1⟩, z 2⟩, z 3⟩, z 4⟩, z 5⟩, z 6⟩
  · have : b.col (T.en ch r q) = _ := congrArg Prod.snd (s.col q)
    simp only [Eight.orc, Equiv.symm_apply_apply]
    refine (congrArg (rdS T.sy · _) this).trans ((congrFun (rd_seg T.sy u fun x => .inr (q, x)) _).trans ?_)
    rw [segL, LinearMap.pi_apply]; dsimp only [enc]; split_ifs <;> rfl
  · rw [s.rt]; refine (congrFun (k 0) n).trans ?_; rw [segL, LinearMap.pi_apply, dif_neg fun y => y.2 x]; rfl
noncomputable def ver : (h.nf.lay h.h).Ver (gates T.N0) where
  A := _
  t := ((HLin.lin _ (lin2 h.enc (fun r c => R.dn (r.nv (ls c))) T.τ)).and
    (h.enc.two.entries T.N0 T.A.1 (fun n => T.ent 0 n ∘ₗ h.txL 6) fun _ _ _ => T.up_vL 0 _)).lmap h.φ
  acc r u ys b e _ s := (and_congr_left' (lin2_iff (C := bytes C) h.enc _ _ T.τ_out r _)).trans ((h.enc.lin_iff _ (Nat.succ_pos 3) (h.reads s).1).trans
    ((h.acc r b e).trans (and_iff_right ⟨h.nf.shape s.y s.rt s.m _ _ h.last.1.ge, (h.reads s).2⟩)).symm)
variable (r0 : (bytes C).Rec)
noncomputable def kin : Kin (bytesB T.sy T.P.p D R h.h) (T.NN T.p1) [id] fun _ _ => True where
  lay j := match j with | ⟨0, _⟩ => h.nf.lay h.h
  ver j := match j with | ⟨0, _⟩ => h.ver
  r0 := r0
  Cφ := Empty
  aφ _ := Empty.elim
  hφ := by simp
noncomputable def neat : ∀ j, ((h.kin r0).lay j).Neat | ⟨0, _⟩ => h.nf.neat h.h
theorem kinds {c b} (o : (h.nf.neat h.h).Ok Fin.val c b) : (c = (1, 7, 0) ∧ b < 1141) ∨ (∃ i < 8, ∃ k < 8, c = (1, i, k + 1) ∧ b = 0) ∨
    (∃ q < 32, c = (2, q, 0) ∧ b < 17) ∨ ∃ q < 32, ∃ k < 10, c = (2, q, k + 1) ∧ b = 0 := by
  have l := h.last.1
  rcases c with ⟨_ | _ | _ | _, i, _ | k⟩ <;> first | exact (Nat.not_lt_zero _ o.2.1).elim | exact False.elim o | skip
  · obtain rfl := (o.2.1 rfl).trans l
    have k : ∀ i < 8, (h.nf.rnd i).length = 68 * nb4 i := fun i x => (h.nf.rnd_len i).trans (if_pos (l ▸ x))
    have : 68 * b < (h.nf.tb 7).length := o.2.2
    simp only [NodeFmt.tb, List.length_append, k, Nat.reduceAdd, Nat.reduceLT, Nat.ofNat_pos, nb4] at this
    exact .inl ⟨rfl, by omega⟩
  · exact .inr (.inl ⟨i, Nat.lt_succ_of_le (o.1.trans l.le), k, o.2.1, rfl, by have : 68 * b < 68 := o.2.2; omega⟩)
  · obtain ⟨⟨q, rfl⟩, o⟩ := o
    simp only [List.length_append, seg_len, cs_len, show (tail 17 []).length = 8 by rw [tail, padB_eq_fast]; rfl] at o
    exact .inr (.inr (.inl ⟨_, q.2, rfl, by omega⟩))
  · obtain ⟨⟨q, rfl⟩, o, x⟩ := o
    simp only [bytesB, h.fmt.1, two, hs, cond_true, List.length_append, List.length_ofFn, cs_len,
      show (tail 18 []).length = 8 by rw [tail, padB_eq_fast]; rfl] at x
    exact .inr (.inr (.inr ⟨_, q.2, k, o.trans_eq h.last.2, rfl, by omega⟩))
noncomputable def cells : ((h.kin r0).wires (h.neat r0)).Ca ↪ Cell 35 :=
  (h.kin r0).cells _ (fun | ⟨0, _⟩ => Fin.valEmbedding) (fun _ c b => cel (cell4 (num4 c b))) fun
  | ⟨0, _⟩, ⟨0, _⟩, c, c', b, b', o, o', e => ⟨rfl, by
    rcases h.kinds o with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
      rcases h.kinds o' with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
      simp only [num4] at e <;> replace e := cell4_inj (by omega) (by omega) e <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega⟩
noncomputable def tests : Tests B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) (h.kin r0).all.X Sc :=
  (((HLin.pure _ (h.nf.lay h.h).Range).and h.ver.t).comap (·.getD 0 r0) fun _ x => ⟨0, .inl x⟩).tests sc4 0 fun _ => some (.inr (.inr ()))
/-- The table of the list 'node', with any weights δ, δ' on fixed zeros. -/
noncomputable def tab (δ δ') := ((((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells (h.cells r0)).keep δ δ'
set_option maxRecDepth 4000 in
theorem tabled (c δ δ') (b0 : (bytes C).Body) : ∃ sl, ∃ s : Tabled (bytesB T.sy T.P.p D R h.h) [id] (fun _ _ => True) (T.grid T.p1 c)
    T.κ.linearIndependent ((h.tab r0 δ δ').Γ (T.grid T.p1 c) T.κ.linearIndependent) sl, s.toKin = h.kin r0 ∧ s.has.Exact := by
  refine (h.kin r0).tabled _ _ (h.neat r0) (h.tests r0) (fun l d => (HLin.tests_iff _ _ _ _ (ub := ub2) ?_ ?_ ?_ l d).trans ?_) δ δ' b0 _
  · rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (sc4_63 e) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])]
  · exact fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩
  · rintro _ _ (w | w | w) _ _ _ _ x
    exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)]
  · exact ⟨fun a => ⟨fun | ⟨0, _⟩ => a, nofun⟩, fun a => a.1 0⟩
end IsFour
end Rig
end LoggedLedger.WideNodeRig
