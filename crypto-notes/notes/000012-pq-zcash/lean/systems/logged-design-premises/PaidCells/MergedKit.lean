import MergedToy.MergedParties
import Checks.ReadBounds
/-! The kit of MergedToy with one fixed witness w0. TOY: the group's equations pin its ports and say that w0 meets the ledger's relation at them;
no witness row is read. The kit's hash is the sponge. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy.OnCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof
  LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K) (w0 : V.par.Wit) (r : NRow)
/-- The fixed witness meets the ledger's relation, in range, at the header's ports. -/
def Pays (hd : Hd V) : Prop := Rel hd.x hd.g (port4 T.sy hd.outer.1) (parse T.σ.pcw hd.rk.1) w0 ∧ w0.Rng hd.x.f
noncomputable def tgt (hd : Hd V) (y : (bytes (car T V)).Port) : Eqs → K
  | none => if Pays T V w0 hd then 0 else 1
  | some (.inl i) => gap T y.1 hd.outer.1 i
  | some (.inr i) => gap T y.2.1 hd.rk.1 i
noncomputable abbrev tp : Tip (bytes (car T V)) F2 B :=
  {T.tip (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e with
    I := Eqs, V' := Eqs, fI := inferInstance, fV' := inferInstance
    n := fun hd y => pin _ _ (tgt T V w0 hd y)
    c2 := (·.2)
    cr := fun _ _ _ ρ => ρ.1.2.1.2.2.1
    wit := fun _ _ => (w0, 0)}
section
variable (h : Byte × Str → Wd 64) (Γ : List (bytes (car T V)).Rec → T.N0.Gam)
  (sl : List (bytes (car T V)).Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → (bytes (car T V)).Body)
noncomputable abbrev kit : Kit (bytes (car T V)) where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨0, 0, r.dL.x1 * (63 + 1), r.dL.x2 * (402 + 1), r.dL.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ _ _ := (r.dL.s1, r.dL.s2, r.dL.s3)
  kind | .one => .inr ((n1 T V Γ).nd (law T .one) one.ε) | .grp => .inl (tp T V w0 r).lf | .app => .inl (ap T V w0)
  ℓ | .app => 1024 | _ => 65536
  depth | .app => 4 | _ => 10
  slots _ := {0}
  pick _ _ := 0
  types _ _ _ := [.grp, .app]
  allowed _ _ := True
  rule _ _ _ L := L.map (·.id) = [.grp, .app]
  fmt id _ τ _ _ _ _ := match id with | .one => T.Zs1 (C := car T V) τ | _ => True
  nm hd _ := hd.nm
  b | .one => one.b | .grp => bL | .app => 0
  law := law T
  h := h
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap | .grp => T.capL (C := car T V) 1024 | .app => T.capL (C := car T V) 16 | .one => T.cap (C := car T V)
  D _ _ _ := ([], 0, 0)
  ε | .one => one.ε | .grp => εL | .app => εA
  Rel id hd q w := match id with
    | .grp => (∀ i, tgt T V w0 hd q i = 0) ∧ w.1 = w0
    | .app => T.σ.pc (C := car T V) q = T.Pk.fn w.2.1 + full (mu (C := car T V) V.hm hd) (T.Fk.fn w.2.2)
    | .one => True
  w0 := (w0, 0)
  emb _ := id
  en := id
  ev cl _ := cl.1
  slice _ _ _ l j Ω := sl l j fun a t => Ω (a, t)
  φ _ _ _ l _ Ω := 1 < l.length → (sl l 0 fun a t => Ω (a, t)).y.2.1 = (sl l 1 fun a t => Ω (a, t)).y.2.1
  α _ _ _ := (r.a * 8 - 0) / (1 + 0)
  Ψ := 0
  wb := r.wb
  W := r.W 64
  W' := 1
theorem leaf (id) : (kit T V w0 r h Γ sl).leaf id ↔ id ≠ .one := by cases id <;> simp [Kit.leaf]
theorem is1 : T.IsOne (C := car T V) T.κ1 (·.1.1.2) (·.1) 0 (std T V) (kit T V w0 r (hB T.sy T.P.p) Γ sl) .one :=
  ⟨T.out, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, by
    rintro ⟨_, hd, st, nv⟩ b rfl
    exact and_congr (and_congr_left' (by rw [if_neg (by simp [Kit.leaf, Rec.pre])]; rfl))
      ⟨fun a => a _ (mem_singleton_self _), fun a _ m => mem_singleton.mp m ▸ a⟩⟩
theorem isG : T.IsLeaf (C := car T V) (std T V) (kit T V w0 r (hB T.sy T.P.p) Γ sl) .grp (tp T V w0 r).lf 1024 128 512 Rig.ntG :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem isA : T.IsLeaf (C := car T V) (std T V) (kit T V w0 r (hB T.sy T.P.p) Γ sl) .app (ap T V w0) 16 0 177 Rig.ntA :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
end
noncomputable abbrev R0 := kit T V w0 r (hB T.sy T.P.p) (fun _ => 0) fun _ _ _ => b0 T V
noncomputable abbrev Y0 := bytesB T.sy T.P.p (std T V) (R0 T V w0 r) rfl
noncomputable abbrev gN := (isG T V w0 r (fun _ => 0) fun _ _ _ => b0 T V).lf ⊥ (fun ρ => T.dL.en ρ.1.2.1.2.2.2.2) (fun _ => T.dL.en_inj _) fun ρ p => mem_image.trans
  ⟨fun ⟨_, m, e⟩ => by obtain ⟨q, rfl⟩ := (T.dL.all _ _).mp m; exact ⟨q, (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e _).symm.trans e⟩,
    fun ⟨q, e⟩ => ⟨_, (T.dL.all _ _).mpr ⟨q, rfl⟩, (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e _).trans e⟩⟩
noncomputable def gx (i j : ℕ) : (Option ((gN T V w0 r).X ⊕ Fin 40 × (Fin 16 ⊕ Dat 512 ⊥)) → B) →ₗ[B] ℕ → B :=
  segL fun m => some (.inl ((gN T V w0 r).ex i j m))
noncomputable def gE : (tp T V w0 r).toSeven.Enc (gates T.N0) (Option ((gN T V w0 r).X ⊕ Fin 40 × (Fin 16 ⊕ Dat 512 ⊥))) (Fin 40) Unit where
  η := pI T.κ 0 640 ∘ₗ gx T V w0 r 1 0
  v := pI T.κ 0 (1623 + 1) ∘ₗ gx T V w0 r 5 0
  v₀ := pI T.κ 1624 (1623 + 1) ∘ₗ gx T V w0 r 5 0
  P i := pI T.κ 0 (0 + 1) ∘ₗ gx T V w0 r (i + 2) 0
  z := pI (fun _ : Fin 1 => 1) 0 (7007 + 1) ∘ₗ gx T V w0 r 6 0
  col q w := some (.inr (q, .inr ⟨Rig.wn w, _root_.id⟩))
  y hd
    | none => (0, if Pays T V w0 hd then 0 else 1)
    | some (.inl i) => (el T.κ (8 * i) ∘ₗ gx T V w0 r 0 2, -el T.κ (8 * i) (rdS T.sy hd.outer.1))
    | some (.inr i) => (el T.κ (8 * i) ∘ₗ gx T V w0 r 0 3, -el T.κ (8 * i) (rdS T.sy hd.rk.1))
  dP _ _ _ _ := pI_le
  dv _ := ⟨po_lt (Nat.lt_succ_self 1623) _, po_lt (Nat.lt_succ_self 1623) _⟩
  dz := Rig.dz_of (tp T V w0 r).toSeven (po_lt (by decide : 7007 < 7008)) rfl rfl T.rK
  same _ _ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  gt _ := plain _ 0 fun _ _ _ _ => rfl
  es ρ := T.dL.st ρ.1.2.1.2.2.2.2
  es_eq _ := T.dL.all _
theorem gR {x u ys b} (e : x.id = .grp) (s : ((gN T V w0 r).lay rfl).Shows x u ys b) : (gE T V w0 r).Reads x (opt _ u) b := by
  obtain ⟨-, m, c⟩ := (isG T V w0 r _ _).acc e s
  have t : ∀ i < 6, T.txt (C := car T V) (b.m (i + 1)) = gx T V w0 r (i + 1) 0 (opt _ u) := fun i l => (congrArg (rdS T.sy) (m i l)).trans
    (rd_seg T.sy (opt _ u) fun m => some (.inl ((gN T V w0 r).ex (i + 1) 0 m)))
  have y := fun j => rd_seg T.sy (opt _ u) fun m => some (.inl ((gN T V w0 r).ex 0 j m))
  refine ⟨?_, comp_eq (t 0 (by decide)), ⟨comp_eq (t 1 (by decide)), comp_eq (t 2 (by decide)),
    comp_eq (t 3 (by decide))⟩, ⟨comp_eq (t 4 (by decide)), comp_eq (t 4 (by decide))⟩, comp_eq (t 5 (by decide)),
    fun q => funext fun w => (congrArg (fun i => rdS T.sy (b.col i) (Rig.wn w)) (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e _)).trans ?_⟩
  · rintro (_ | i | i)
    · exact (zero_add _).symm
    · exact (sub_eq_add_neg _ _).trans (congrArg (· + _) (comp_eq ((congrArg (fun y => rdS T.sy y.1) s.y).trans (y 2))))
    · exact (sub_eq_add_neg _ _).trans (congrArg (· + _) (comp_eq ((congrArg (fun y => rdS T.sy y.2.1) s.y).trans (y 3))))
  refine (congrArg (rdS T.sy · _) (c q)).trans ((congrFun (rd_seg T.sy u _) _).trans ?_)
  rw [segL, LinearMap.pi_apply, dif_pos ⟨(Rig.wn w).2, _root_.id⟩]; rfl
noncomputable def G : T.Grp (C := car T V) (std T V) (R := R0 T V w0 r) rfl .grp :=
  { gN T V w0 r with
    Z := (tp T V w0 r).toSeven
    e := gE T V w0 r
    τ1 := T.tip_τ (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e
    kb := (T.G r).kb
    ker := (T.G r).ker
    qn := .refl _
    pc := rfl
    acc x u ys b e s := ⟨gR T V w0 r e s, ((isG T V w0 r _ _).acc e s).1⟩
    own _ _ _ _ n := absurd rfl n }
noncomputable def Ap : T.App (C := car T V) (std T V) (R := R0 T V w0 r) rfl (W T V) .app :=
  Rig.app (isA T V w0 r _ _) T.sz T.s0 (exQ T V).choose_spec.2.1 (exQ T V).choose_spec.2.2.2 (T.Ap r).prod
theorem okG {c b} (o : ((G T V w0 r).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 0 c := by
  rcases (G T V w0 r).kinds o with ⟨i, l : i ≤ 6, ⟨rfl, x : _ < T.std.fl ((if i = 0 then 56 else 16) + (Nat.rec 2048 (fun i _ => Rig.ntG i) i : ℕ))⟩ |
    ⟨rfl, x : _ < T.std.fl (if i = 0 then 64 + 128 else 64)⟩ | ⟨k, x : k < 3, rfl, rfl⟩⟩ | ⟨q, ⟨rfl, x : _ < T.std.fl (16 + 512)⟩ | ⟨k, x : k < 10, rfl, rfl⟩⟩
  iterate 2 rw [Full.fl] at x; interval_cases i <;> exact ⟨by decide, by decide, by decide, (Nat.lt_of_mul_lt_mul_left x).trans_eq (by decide)⟩
  · simp only [nbP]; split_ifs <;> omega
  · rw [Full.fl] at x; exact ⟨Nat.lt_succ_self 2, q.2, Nat.succ_pos _, show _ < 8 by omega⟩
  · exact ⟨Nat.lt_succ_self 2, q.2, show k + 1 < 11 by omega, one_pos⟩
theorem okA {c b} (o : ((Ap T V w0 r).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 1 c := by
  rcases (Ap T V w0 r).kinds o with ⟨i, l : i ≤ 2, ⟨rfl, x : _ < T.std.fl ((if i = 0 then 56 else 16) + (Nat.rec 2048 (fun i _ => Rig.ntA i) i : ℕ))⟩ |
    ⟨rfl, x : _ < T.std.fl (if i = 0 then 64 + 0 else 64)⟩ | ⟨k, x : k < 0, -⟩⟩ | ⟨⟨q, l : q < 37⟩, ⟨rfl, x : _ < T.std.fl (16 + 177)⟩ | ⟨k, x : k < 4, rfl, rfl⟩⟩
  iterate 2 rw [Full.fl] at x; interval_cases i <;> exact ⟨by decide, by decide, by decide, (Nat.lt_of_mul_lt_mul_left x).trans_eq (by decide)⟩
  · omega
  · rw [Full.fl] at x; simp only [nbP]; split_ifs <;> omega
  · simp only [nbP]; split_ifs <;> omega
noncomputable abbrev kin := (G T V w0 r).two (Ap T V w0 r) (r0 T V w0)
def q2 : ∀ j, ((kin T V w0 r).lay j).Q ↪ ℕ | ⟨0, _⟩ => Fin.valEmbedding | ⟨1, _⟩ => Fin.valEmbedding
theorem fit2 : ∀ j c b, ((G T V w0 r).neat2 (Ap T V w0 r) (r0 T V w0) j).Ok (q2 T V w0 r j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c
  | ⟨0, _⟩, _, _, o => ⟨two_pos, okG T V w0 r o⟩ | ⟨1, _⟩, _, _, o => ⟨one_lt_two, okA T V w0 r o⟩
/-- The list of the slot. -/
noncomputable def pair : T.Kind (C := car T V) K1 (std T V) (R0 := R0 T V w0 r) rfl (r0 T V w0) T.p [.grp, .app] :=
  .pair (G T V w0 r) (Ap T V w0 r) (Kin.cellsP _ _ _ (fit2 T V w0 r)) hints (Kin.apartP _ _ _ (fit2 T V w0 r))
noncomputable irreducible_def gam := ((pair T V w0 r).tab.keep 0 0).Γ (S := T.NN T.p1) (T.grid T.p1 0) T.κ.linearIndependent
theorem tabled : ∃ sl : List (bytes (car T V)).Rec → ℕ → _ → (bytes (car T V)).Body, ∃ s : Tabled (Y0 T V w0 r) [.grp, .app] (fun _ y => (y (0 : Fin 2)).2.1 = (y (1 : Fin 2)).2.1) (T.grid1 T.co1) T.κ.linearIndependent
    (gam T V w0 r) sl, s.lay = (kin T V w0 r).lay ∧ s.has.Exact := by
  obtain ⟨sl, s, e, x⟩ := (G T V w0 r).paired (Ap T V w0 r) (r0 T V w0) 0 0 0 (b0 T V) _ hints (Kin.apartP _ _ _ (fit2 T V w0 r))
  obtain ⟨sl', s', e', x'⟩ := T.move T.co1 s (b0 T V)
  rw [gam_def]
  exact ⟨sl', s', e'.trans (congrArg Kin.lay e), x' x⟩
noncomputable irreducible_def sl := (tabled T V w0 r).choose
theorem sl_spec : ∃ s : Tabled (Y0 T V w0 r) [.grp, .app] (fun _ y => (y (0 : Fin 2)).2.1 = (y (1 : Fin 2)).2.1) (T.grid1 T.co1) T.κ.linearIndependent
    (gam T V w0 r) (sl T V w0 r), s.lay = (kin T V w0 r).lay ∧ s.has.Exact := sl_def T V w0 r ▸ (tabled T V w0 r).choose_spec
/-- In format, and passes Check. -/
def Fine (j : Fin 2) (x : (bytes (car T V)).Rec) (b : (bytes (car T V)).Body) : Prop := ((kin T V w0 r).lay j).Range x ∧
  (framed (R0 T V w0 r) (std T V).w).sys.Check x b ∧ ∃ u ys, ((kin T V w0 r).lay j).Shows x u ys b
/-- A fine pair whose bodies agree on y.2.1 has rows that solve the slot and vanish off the used rows, and the slices of their word are Same as the two bodies. -/
theorem rows {g a bg ba} (ig : g.id = .grp) (ia : a.id = .app) (fg : Fine T V w0 r 0 g bg) (fa : Fine T V w0 r 1 a ba) (pc : bg.y.2.1 = ba.y.2.1) :
    ∃ Wr, (∀ i j k, ¬ Rig.Used1 i → Wr ((i, j), k) = 0) ∧ (rebase (T.M1 T.co1) T.A.1).Eqs Wr (0 : Fin 1) (gam T V w0 r [g, a]) 0 ∧
      let u := fun j => sl T V w0 r [g, a] j ((rebase (T.M1 T.co1) T.A.1).word Wr (0 : Fin 1))
      Same (S := (framed (R0 T V w0 r) (std T V).w).sys) g (u 0) bg ∧ Same (S := (framed (R0 T V w0 r) (std T V).w).sys) a (u 1) ba := by
  obtain ⟨s, e, x⟩ := sl_spec T V w0 r
  have ad : [g, a].map (·.id) = [Mt.grp, Mt.app] := by rw [List.map_cons, ig, List.map_singleton, ia]
  have : ∀ j : Fin 2, ∃ d, (framed (R0 T V w0 r) (std T V).w).sys.Check ([g, a].getD j s.r0) ((s.lay j).body ([g, a].getD j s.r0) d) ∧
      Same ([g, a].getD j s.r0) ((s.lay j).body ([g, a].getD j s.r0) d) (![bg, ba] j) ∧ (s.lay j).Range ([g, a].getD j s.r0) := fun j => by
    have f : Fine T V w0 r j ([g, a].getD j s.r0) (![bg, ba] j) := by fin_cases j; exacts [fg, fa]
    obtain ⟨f1, f2, _, _, f3⟩ : (s.lay j).Range ([g, a].getD j s.r0) ∧ (framed (R0 T V w0 r) (std T V).w).sys.Check ([g, a].getD j s.r0) (![bg, ba] j) ∧
      ∃ u ys, (s.lay j).Shows ([g, a].getD j s.r0) u ys (![bg, ba] j) := by rw [congrFun e j]; exact f
    exact (onto_same (s.ver j) (s.dom ad j).2 f1 f3 f2).imp fun _ z => ⟨z.1, z.2, f1⟩
  choose d c m g' using this
  have y := fun j => (Tau.first.inj ((m j).1 0 (Nat.zero_le _))).1
  obtain ⟨W0, w⟩ := (s.has.closure (T.grid1 T.co1) T.κ.linearIndependent {T.N1ok with} rfl (T.fixed1 _).1 (T.fixed1 _).2
    (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) fun j => (s.dom ad j).2).2 x (fun z => d z.1 z.2)
    ⟨fun j => ⟨g' j, c j⟩, (congrArg (·.2.1) (y 0)).trans (pc.trans (congrArg (·.2.1) (y 1)).symm)⟩
  obtain ⟨w1, w2⟩ := w _ ((T.grid1 T.co1).pr.injective.extend_apply W0 0)
  rw [← s.Γ_eq] at w1
  refine ⟨_, fun i j k n => ?_, solved (C := car T V) (N := T.M1 T.co1) T.A w1, ?_⟩
  · exact (congrArg _ (Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n ((congrArg (Rig.Used1 ·.1.1) e).mp (Rig.used1 z)))).trans (Matrix.mulVec_zero _)
  simp only [(rebase_eq (T.M1 T.co1) T.A.1 _ _).2, Matrix.mulVec_mulVec, T.A.mul_inv, Matrix.one_mulVec]
  have k := fun j : Fin 2 => (s.slice_eq [g, a] j _).trans (congrFun w2 j)
  exact ⟨(congrArg (Same _ · _) (k 0)).mpr (m 0), (congrArg (Same _ · _) (k 1)).mpr (m 1)⟩
/-- With T.P.RC = 0, the slices of the word 0 are bodies spelled by zeros. -/
theorem zero_slice (rc : T.P.RC = 0) (l) (j : Fin 2) : ∃ x0, sl T V w0 r l j 0 = ((kin T V w0 r).lay j).body (l.getD j x0) 0 := by
  obtain ⟨s, e, -⟩ := sl_spec T V w0 r
  have z : ∀ x, ((T.grid1 T.co1).rd x 0).1 = 0 := fun x => by
    have := (T.grid1 T.co1).rd_eq x 0 0 (funext fun _ => (map_zero _).symm)
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at this
    refine (congrArg Prod.fst this).trans ?_
    have c : FlatLedger.Gate.chiInvS (T.P.sta (0 : Fin 1640 → F2)) = 0 := by
      funext a b; simp [FlatLedger.Gate.chiInvS, FlatLedger.Gate.chiInv, FlatLedger.Gate.chi, Kec.sta]
    show T.P.sg (T.P.L.symm (FlatLedger.Gate.chiInvS (T.P.sta 0))) = 0
    rw [c, map_zero, map_zero]
  refine ⟨s.r0, ((s.slice_eq l j 0).trans ?_).trans (show (s.lay j).body (l.getD j s.r0) 0 = _ by rw [congrFun e j])⟩
  refine congrArg ((s.lay j).body _) (funext fun x => ?_)
  show (T.grid1 T.co1).parse _ 0 _ _ = 0
  simp only [Grid.parse, Pi.zero_apply, z, p_zero T rc]
  cases s.T.prev _ <;> simp
end MergedToy.OnCells
