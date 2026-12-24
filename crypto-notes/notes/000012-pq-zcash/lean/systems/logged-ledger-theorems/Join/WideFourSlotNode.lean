import Join.BinaryBasisRows
import Join.FourSlotCloses
/-! The four-slot node of the format at j = 35, on bytes: gates, cells, rows, words, and the table of a slot over such a node. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
section
variable {B E : Type} [Field B] [Field E] [Algebra B E] {w : ℕ} (bas : ℕ → E[X]) (κ : Fin w → E) (o n : ℕ)
/-- n elements from element o on, as coefficients on bas. -/
noncomputable irreducible_def pb : (ℕ → B) →ₗ[B] E[X] :=
  ∑ i ∈ range n, (LinearMap.toSpanSingleton E _ (bas i)).restrictScalars B ∘ₗ el κ (w * (o + i))
theorem pb_deg {bas : ℕ → E[X]} {n d} (h : ∀ i < n, (bas i).natDegree ≤ d) (a : ℕ → B) : (pb bas κ o n a).natDegree ≤ d := by
  rw [pb_def, LinearMap.sum_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_smul_le _ _).trans (h i (mem_range.mp m))
theorem pb_nov (a : ℕ → B) : (pb (nov E) κ o (n + 1) a).natDegree ≤ n :=
  pb_deg _ _ (fun i l => (natDegree_eq_of_degree_eq_some (nov_deg E i)).trans_le (by omega)) a
end
/-- Symbol y of a text on n blocks: 64 a block, then lane 16; and back. -/
def spot (n y : ℕ) : ℕ := if y < 64 * n then 68 * (y / 64) + y % 64 else 68 * ((y - 64 * n) / 4) + 64 + (y - 64 * n) % 4
def back (n m : ℕ) : ℕ := if m % 68 < 64 then 64 * (m / 68) + m % 68 else 64 * n + 4 * (m / 68) + (m % 68 - 64)
theorem back_spot {n y : ℕ} (h : y < 68 * n) : spot n y < 68 * n ∧ back n (spot n y) = y := by
  unfold back spot; split_ifs <;> omega
def nb4 : ℕ → ℕ | 0 => 32 | 1 => 117 | 2 => 157 | 3 => 356 | 4 => 230 | 5 => 3 | 6 => 193 | _ => 53
def ln4 : ℕ → ℕ | 0 => 2048 | 1 => 7952 | 2 => 10624 | 3 => 24168 | 4 => 15584 | 5 => 160 | 6 => 13120 | _ => 3560
def z4 (i m : ℕ) : Prop := ln4 i ≤ back (nb4 i) m ∨ (i = 7 ∧ 68 * 52 + 40 ≤ m)
def zi (c : ℕ) : ℕ := if c % 2 = 1 then 1600 + c / 2 else if c / 2 < 1600 then c / 2 else c / 2 + 1792
section
variable {B K' K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
variable (B K' K ι) in
/-- State at entries 0-1,599, phases at 1,600-1,603, the selector at 1,620; any 98 further gates that read no hint; any points, bases,
layouts and draws; A gives the entries of a row from its coefficients. -/
structure Rig extends Tow B K' K ι where
  ρ : (∀ x, (P.ρ (.inl x)).1 < 1600) ∧ (∀ o, (P.ρ (.inr (.inl o))).1 = 1600 + o) ∧ (P.ρ (.inr (.inr ()))).1 = 1620
  sy : Byte × Byte ≃ B
  xg : Fin 98 → MvPolynomial (Fin 1640) K
  xg_deg : ∀ i, (xg i).totalDegree ≤ 4
  xg_seen : ∀ i v v', (∀ n, Seen n → v n = v' n) → MvPolynomial.eval v (xg i) = MvPolynomial.eval v' (xg i)
  τ : K
  τ_out : ∀ x, algebraMap K' K x ≠ τ
  βK : Basis (Fin 128) F2 K
  x1 : Fin (63 + 1) ↪ K
  x2 : Fin (4 * 35 + 3) ↪ K
  z : Fin 4 ↪ K
  pt : Fin 64 × Fin 1024 ≃ (univ : Finset B)
  lo : ClaimLayer.Layout F2 B (Fin 16 × Fin 2) 2 1640
  lo1 : ClaimLayer.Layout F2 B (Fin 16 × Fin 1) 1 1640
  A : (Matrix (Fin 1640) (Fin 1640) F2)ˣ
  d4 : Drw 32 (1 + 1 / 2 ^ 10)
  d1 : Drw 23 (1 + 1 / 2 ^ 10)
namespace Rig
variable (T : Rig B K' K ι)
/-- Forward gates 0-71, backward gates 72-143, the constant 242. -/
def g : Option (Bool × (Fin 68 ⊕ Fin 4)) ↪ Fin 243 where
  toFun o := o.elim 242 fun z => ⟨cond z.1 0 72 + finSumFinEquiv z.2, by have := (finSumFinEquiv z.2).2; cases z.1 <;> simp <;> omega⟩
  inj' := by decide +kernel
attribute [irreducible] g
def a2 (j : Fin 35) : Fin (4 * 35 + 3) := ⟨4 * j + 0, by omega⟩
def pos : (ι × ZMod 5) ⊕ Unit ↪ Fin 13 × Fin 128 where
  toFun := Sum.elim (fun x => (⟨T.P.ρ (.inl x) / 128, by have := T.ρ.1 x; omega⟩, ⟨T.P.ρ (.inl x) % 128, by omega⟩)) fun _ => (12, 64)
  inj' := by
    rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff] at e
    exacts [congrArg _ (Sum.inl.inj (T.P.ρ.injective (Fin.ext (by omega)))), by have := T.ρ.1 a; omega, by have := T.ρ.1 b; omega, rfl]
abbrev I := (Fin 17 × Fin 68) × Fin 2
abbrev Co (K : Type) := (Fin 4 → Fin (63 + 1) → Fin (4 * 35 + 3) → I × Fin 16 → K) × (Eqn 35 → Fin (63 + 1) → Fin (4 * 35 + 3) → Fin 1640 → K)
noncomputable def gate : Fin 243 → MvPolynomial (Fin 1640) K :=
  Function.extend g T.P.gate fun i => if h : i.1 - 144 < 98 then T.xg ⟨_, h⟩ else 0
theorem gate_g (x) : T.gate (g x) = T.P.gate x := by rw [gate, g.injective.extend_apply]
noncomputable abbrev N0 : NodeRounds.Sys F2 B K (Fin 16) I (Fin (63 + 1)) (Fin (4 * 35 + 3)) (Fin (454 + 1)) (Eqn 35) (Vr 35) Empty :=
  {T.toTow.N0 with m := 243, w := 128, gate := T.gate, co := 0, U := 0, mon := mon3, p1 := T.x1, p2 := T.x2
                   pk := fun _ => packs T.βK a2 finProdFinEquiv.toEmbedding T.nd T.pos}
theorem N0ok : T.N0.OK :=
  {T.toTow.N0ok with
    deg := fun j => by
      show (T.gate j).totalDegree ≤ 4
      unfold gate Function.extend; split_ifs
      · exact T.P.gate_deg _
      · dsimp only; split_ifs; exacts [T.xg_deg _, by simp]
    i1 := T.x1.injective, i2 := T.x2.injective
    mon_inj := mon3_inj, mon_deg := mon3_deg, bin := fun θ h γ => (T.toTow.N0ok.bin θ h γ).imp_left Nat.le_succ_of_le, Θ := by norm_num}
noncomputable abbrev pack : Pack F2 B I (Fin 16) (Fin 17 × Fin 68) 1640 univ :=
  ⟨_, T.d4.Ω, _, 2, T.lo, ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm, fun ω q => T.pt (T.d4.op ω q),
    (1 + 1 / 2 ^ 10) * ((5367 : ℕ) / 65536) ^ 32⟩
theorem packok : T.pack.OK (rebase T.N0 T.A.1) :=
  ⟨rebase_ok _ _ T.N0ok, by norm_num, by norm_num, by positivity, T.d4.cov (by norm_num) T.pt.toEmbedding⟩
/-- The entries of v, and its coefficients. -/
noncomputable def ent (o : ℕ) (n : Fin 1640) : (ℕ → B) →ₗ[B] K := el T.κ (8 * (o + n))
noncomputable def vL (o : ℕ) : (ℕ → B) →ₗ[B] Fin 1640 → K := upL B T.A⁻¹.1 ∘ₗ LinearMap.pi (T.ent o)
theorem up_vL (o u) : upL B T.A.1 (fun n => T.vL o u n + 0) = fun n => T.ent o n u := by
  simp only [add_zero]; exact up_up _ T.A
attribute [irreducible] vL
variable (p : Co K)
noncomputable abbrev NN := {T.N0 with co := p.1, U := fun _ => p.2}
theorem β_ind : LinearIndependent F2 fun u : Fin 8 => algebraMap B K (T.β (u.castAdd 8)) :=
  (T.β.linearIndependent.comp _ (Fin.castAdd_injective 8 8)).map' (IsScalarTower.toAlgHom F2 B K).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraMap B K).injective)
noncomputable def holds := Kec.packed (S := T.NN p) T.P g T.gate_g _ _ T.β_ind T.κ.linearIndependent
/-- Group g = 142c + b, lane a: bit a mod 16 of symbol 4 (g div 2) + a div 16 of a column, phase g mod 2. -/
def row (z : Fin 4 × Fin (63 + 1) × Fin (4 * 35 + 3)) : I × Fin 16 := let y := spot 17 (4 * ((142 * z.1 + z.2.2) / 2) + z.2.1 / 16)
  (((Fin.ofNat _ (y / 68), Fin.ofNat _ y), Fin.ofNat _ z.2.2), Fin.ofNat _ z.2.1)
theorem rows_inj : Function.Injective fun z : Fin 4 × ((Cell 35 × Fin 4) ⊕ Fin 128) => row (z.1, pc (z.2.map id some)) := fun x y e => by
  have k : ∀ x : (Cell 35 × Fin 4) ⊕ Fin 128, (pc (x.map id some)).2.1 < 142 := by
    rintro (x | x); exacts [show 4 * _ + _ < _ by omega, show 4 * 35 + _ / 64 < _ by omega]
  have := k x.2; have := k y.2
  have i := (pc (j := 35)).injective.comp (Function.injective_id.sumMap (Option.some_injective _))
  suffices x.1 = y.1 ∧ pc (x.2.map id some) = pc (y.2.map id some) from Prod.ext this.1 (i this.2)
  simp only [row, Prod.ext_iff, Fin.ext_iff, Fin.val_ofNat] at e ⊢
  generalize pc (x.2.map id some) = a, pc (y.2.map id some) = b at *
  obtain ⟨a1, a2⟩ := back_spot (n := 17) (y := 4 * ((142 * x.1 + a.2) / 2) + a.1 / 16) (by omega)
  obtain ⟨b1, b2⟩ := back_spot (n := 17) (y := 4 * ((142 * y.1 + b.2) / 2) + b.1 / 16) (by omega)
  generalize spot 17 (4 * ((142 * x.1 + a.2) / 2) + a.1 / 16) = u, spot 17 (4 * ((142 * y.1 + b.2) / 2) + b.1 / 16) = v at *
  obtain rfl : u = v := by omega
  omega
noncomputable def grid (c : Fin 4) : Grid (Cell 35) (Fin 2) ((Cell 35 × Fam) ⊕ Sc) (T.holds p) c (Fin 128) where
  βK := T.βK
  pc := pc
  pr := ⟨fun x => row (c, pc (x.map id some)), fun x y e => (Prod.mk.inj (@rows_inj (c, x) (c, y) e)).2⟩
  hn := hn (finrank_eq_card_basis T.β)
  unread j v v' h := by
    have s : ∀ n, Seen n → v n = v' n := fun n s => h n fun ⟨z, e⟩ => by
      have : 1604 + 20 * z.1.1 + _ % 16 = n.1 := congrArg Fin.val e
      unfold Seen at s; omega
    show MvPolynomial.eval v (T.gate j) = MvPolynomial.eval v' (T.gate j)
    unfold gate Function.extend; split_ifs
    · refine T.P.reads (fun x => s _ ?_) _
      rcases x with x | x | x
      exacts [.inl (by have := T.ρ.1 x; omega), .inl (by have := T.ρ.2.1 x; omega), .inr (by rw [T.ρ.2.2]; decide)]
    · dsimp only; split_ifs; exacts [T.xg_seen _ _ _ s, by simp]
  pe := pe
  x0 := 0
  ub := Sum.elim 0 ub2
  rd x o := (T.holds p).inp (Function.extend T.nd (fun y => T.βK.repr (o (finProdFinEquiv (x.2, (T.pos y).1))) (T.pos y).2) 0)
  rd_eq x r w e := by
    have k : ∀ w', (∀ y, w' (T.nd y) = w (T.nd y)) → (T.holds p).inp w' = (T.holds p).inp w := fun _ h =>
      Prod.ext (congrArg (fun s => T.P.sg (FlatLedger.Gate.In _ s)) (by funext a b; exact h (.inl (a, b)))) (h (.inr ()))
    exact k _ fun y => by rw [T.nd.injective.extend_apply]; exact unpack T.βK a2 finProdFinEquiv.toEmbedding T.nd T.pos x.2 r w e y
noncomputable def p1 : Co K := (fun c => (T.grid 0 c).co, (T.grid 0 0).U)
theorem fixed (c) : T.p1.1 c = (T.grid p c).co ∧ T.p1.2 = (T.grid p c).U := ⟨rfl, rfl⟩
attribute [irreducible] p1
abbrev Ch := (Fin (696 + 1) → (Fin 17 → K') × (Fin 68 → K')) ×
  ((Vr 35 → K) × (Fin (63 + 1) → K) × (Fin 4 × Fin (454 + 1) → K)) × K × T.N0.Th × T.d4.Ω
noncomputable def mP : Fin 4 → Option (Fin 4) → (ℕ → B) →ₗ[B] K[X]
  | 0, some c => pb (nov _) T.κ (316 * c) (315 + 1)
  | 0, none => pb (fun i => Lagrange.basis univ T.N0.p1 (Fin.ofNat _ i)) T.κ (316 * 4) 64
  | 1, some c => pb (nov _) T.κ (711 * c) (710 + 1) | 1, none => pb (nov _) T.κ (711 * 4) (176 + 1)
  | 2, some c => pb (X ^ ·) T.κ (487 * c) 487 | 3, none => pb (nov _) T.κ 13 (6 + 1) | _, _ => 0
end Rig
end
namespace Rig
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] (T : Rig B K' C.K ι)
def tx (i : ℕ) (m : (bytes C).Msg) : ℕ → B := rdS T.sy m.1.1 ∘ spot (nb4 i)
variable (ch : C.Chal → T.Ch) (sl : C.Sl → Fin 4) (ev : C.Cl → C.K) (Γ : C.Hd → C.Sl → List (bytes C).Rec → T.N0.Gam)
noncomputable abbrev node : Eight (bytes C) F2 B K' 63 454 where
  J := Fin 16
  I := I
  I1 := Fin 17
  I2 := Fin 68
  A2 := Fin (4 * 35 + 3)
  E := Eqn 35
  σ := Vr 35
  Q := Empty
  N0 := rebase T.N0 T.A.1
  P := T.pack
  nf := 1
  z := T.z
  Uf _ e a b := dn T.A.1 (T.p1.2 e a b)
  np := 35
  pi := ⟨a2, fun _ _ e => by simp only [a2, Fin.ext_iff] at e ⊢; omega⟩
  fam := 0
  co _ := T.p1.1
  sl := sl
  ix a := finProdFinEquiv (T.pt.symm a)
  col s i := rdS T.sy s (68 * i.1 + i.2)
  c1 ρ := (ch ρ).1
  c2 ρ := (ch ρ).2.1
  cK ρ := (ch ρ).2.2.1
  c7 ρ := (ch ρ).2.2.2.1
  c8 ρ := (ch ρ).2.2.2.2
  mg m := pb (nov _) T.κ' 0 (3975 + 1) (T.tx 1 m)
  mP i m c := T.mP i c (T.tx (i + 2) m)
  mJ m := pb (nov _) T.κ 0 (12 + 1) (T.tx 5 m)
  mv m := T.vL 0 (T.tx 6 m)
  m8 m := pb (nov _) (fun _ : Fin 1 => 1) 0 (3535 + 1) (T.tx 7 m ∘ zi)
  ev := ev
  Γ := Γ
/-- The zeros of the format. -/
def Zs : (bytes C).T → Prop
  | .first _ r => ∀ m, z4 0 m → rdS T.sy r.2.1 m = 0
  | .next τ x => Zs τ ∧ ∀ m, z4 (round τ + 1) m → rdS T.sy x.1.1 m = 0
def cap (rt : (bytes C).Root) (q : ℕ) : Wd 64 := (hshB T.sy).symm fun o => rdS T.sy rt.2.1 (spot 32 (32 * (q / 1024) + o))
end Rig
end LoggedLedger.WideNodeRig
