import Join.EightRoundKitType
import Join.LayoutHypotheses
import Join.KeccakGates
import Join.ShapeFits
/-! A four-slot node on lists of symbols, with its round errors and its kit. That it closes on itself (its slots can hold nodes of the
same type) is `closes` in Join/ClosedNodeType.lean. The byte format lays the messages out differently: see Join/FourSlotNode.lean. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs
variable {B K' K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
noncomputable def emb {α β : Type} [Finite α] [Finite β] (h : Nat.card α ≤ Nat.card β) : α ↪ β :=
  (Finite.equivFin α).toEmbedding.trans ((Fin.castLEEmb h).trans (Finite.equivFin β).symm.toEmbedding)
noncomputable def lawOf {α β : Type} [Fintype α] [Finite β] [Inhabited α] (c : α → β) : Law α :=
  have : Nonempty β := ⟨c default⟩
  have := Fintype.ofFinite β
  (Law.uniform β).map (Function.invFun c)
theorem unif_of {α β : Type} [Fintype α] [Finite β] {i : Fintype β} [Inhabited α] {c : α → β} (h : Function.Surjective c) :
    Unif (lawOf c) c := fun P => by
  obtain rfl := Subsingleton.elim (Fintype.ofFinite β) i
  simp only [lawOf, Law.P, Law.E_map, Function.rightInverse_invFun h _]
  simp only [Law.E, Law.uniform, ← mul_sum, sum_ind]
  rw [one_div_mul_eq_div]
/-- An element on w symbols from place o; a polynomial of n such elements. -/
noncomputable def el {E : Type} [Field E] [Algebra B E] {w : ℕ} (κ : Fin w → E) (o : ℕ) : (ℕ → B) →ₗ[B] E :=
  ∑ u : Fin w, (LinearMap.proj (o + u) : (ℕ → B) →ₗ[B] B).smulRight (κ u)
noncomputable def po {E : Type} [Field E] [Algebra B E] {w : ℕ} (κ : Fin w → E) (o n : ℕ) : (ℕ → B) →ₗ[B] E[X] :=
  ∑ i ∈ range n, (monomial i).restrictScalars B ∘ₗ el κ (w * (o + i))
theorem po_deg {E : Type} [Field E] [Algebra B E] {w : ℕ} (κ : Fin w → E) (o n : ℕ) (a : ℕ → B) :
    (po κ o (n + 1) a).natDegree ≤ n := by
  rw [po, LinearMap.sum_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i h => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp h))
attribute [irreducible] po emb
variable (B K' K ι) in
/-- Bases of the tower, any permutation of twelve chi rounds on 1,600 bits, any tags and padding symbol. -/
structure Tow where
  β : Basis (Fin 16) F2 B
  κ' : Basis (Fin 2) B K'
  κ : Basis (Fin 8) B K
  P : Kec B K ι (Fin 68) (Fin 4) 1640
  cι : Nat.card ι = 320
  tag : ℕ → Fin 3 → B
  pad : B
namespace Tow
variable (T : Tow B K' K ι)
section
include T
theorem cB : Nat.card B = 2 ^ 16 := by rw [Nat.card_congr T.β.equivFun.toEquiv]; simp
theorem cK : Nat.card K = 2 ^ 128 := by rw [Nat.card_congr T.κ.equivFun.toEquiv, Nat.card_fun, T.cB]; simp
theorem rK : finrank F2 K = 128 := by
  have := Module.Finite.of_basis T.β
  rw [← finrank_mul_finrank F2 B K, finrank_eq_card_basis T.β, finrank_eq_card_basis T.κ]; rfl
end
noncomputable def g : Option (Bool × (Fin 68 ⊕ Fin 4)) ↪ Fin 244 := emb (by simp)
noncomputable def a2 : (Fin 31 × Fin 4) ⊕ Fin 3 ↪ Fin 127 := emb (by simp)
noncomputable def t2 : Fin 31 × Fin 13 ↪ Fin (402 + 1) := emb (by simp)
noncomputable def nd : (ι × ZMod 5) ⊕ Unit ↪ Fin 1640 := ((Function.Embedding.refl _).sumMap .inr).trans T.P.ρ
noncomputable def pos : (ι × ZMod 5) ⊕ Unit ↪ Fin 13 × Fin 128 := emb (by simp only [Nat.card_sum, Nat.card_prod, T.cι]; simp)
noncomputable def βK : Basis (Fin 128) F2 K := finBasisOfFinrankEq F2 K T.rK
noncomputable def pts (n : ℕ) (h : n ≤ 2 ^ 128 := by norm_num) : Fin n ↪ K := emb (by rw [T.cK]; simpa using h)
abbrev I := (Fin 16 × Fin 63) × Fin 2
abbrev E := Fin 3 → Fin 1024
noncomputable abbrev N0 : NodeRounds.Sys F2 B K (Fin 16) I (Fin (63 + 1)) (Fin 127) (Fin (402 + 1)) E (Fin 3 × Fin 1024) Empty where
  k := 1640
  m := 244
  d := 4
  r := 696
  Θ := 5367
  cb := 4
  w := 127
  β := T.β
  βs := T.β.traceDual
  tr := Algebra.trace F2 B
  gate := Function.extend g T.P.gate 0
  p1 := T.pts _
  p2 := T.pts _
  co := 0
  U := 0
  pk _ := packs T.βK (fun j => a2 (.inl (j, 0))) t2 T.nd T.pos
  mon e := ∑ i, Finsupp.single (i, e i) 1
  Dom := univ
  Th := {θ | (minpoly F2 θ).natDegree = finrank F2 K}
  bin := ClaimLayer.rep F2
  St := Empty.elim
theorem N0ok : T.N0.OK where
  dual j j' := by convert NodeRounds.dual_exists T.β j j' using 1; congr!
  k1 := by norm_num
  d1 := by norm_num
  deg j := by
    show (Function.extend g T.P.gate 0 j).totalDegree ≤ 4
    unfold Function.extend; split_ifs
    exacts [T.P.gate_deg _, by simp]
  i1 := (T.pts _).injective
  i2 := (T.pts _).injective
  two := by simp
  mon_inj a b e := funext fun i => by
    have := DFunLike.congr_fun e (i, a i)
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, ite_and] at this
    exact this.symm
  mon_deg e := by simp [Fin.sum_univ_three, Finsupp.sum_add_index']
  Th_ne := by
    obtain ⟨θ, h⟩ := Field.exists_primitive_element F2 K
    exact ⟨θ, mem_filter.mpr ⟨mem_univ _, (Field.primitive_element_iff_minpoly_natDegree_eq _ θ).mp h⟩⟩
  bin θ h γ := by
    refine ⟨?_, rep_val ⟨θ, (mem_filter.mp h).2⟩ γ⟩
    rcases rep_deg (F := F2) θ γ with d | d
    · rw [T.rK] at d
      exact ((ClaimLayer.deg_lt_iff _ _).mp d).elim (fun e => (congrArg natDegree e).trans_le (Nat.zero_le _)) Nat.le_of_lt_succ
    · exact (congrArg natDegree d).trans_le (Nat.zero_le _)
  disj q := q.elim
  Θ := by norm_num
abbrev Last := ClaimLayer.Coin7 (Fin 64) (Fin 1024) 32
noncomputable def pt : Fin 64 × Fin 1024 ≃ (univ : Finset B) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, card_univ, ← Nat.card_eq_fintype_card (α := B), T.cB]; simp)
noncomputable def st (ρ : Last) (q : Fin 32) : Fin 64 := (equivFinOfCardEq ρ.1.2).symm q
noncomputable def lo : ClaimLayer.Layout F2 B (Fin 16 × Fin 2) 2 1640 :=
  (ClaimLayer.layout_exists (k₀ := 1640) T.β (X ^ 2) (monic_X_pow _) (natDegree_X_pow _) (by norm_num)).choose
noncomputable abbrev pack : Pack F2 B I (Fin 16) (Fin 16 × Fin 63) 1640 univ where
  J' := Fin 16 × Fin 2
  Ω := Last
  Q' := Fin 32
  fΩ := Fintype.ofFinite _
  μ := 2
  y := T.lo
  rw := ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  op ρ q := T.pt (st ρ q, ρ.2 (st ρ q))
  e8 := (5367 / 65536) ^ 32
theorem packok : T.pack.OK T.N0 := ⟨T.N0ok, by norm_num, by norm_num, by positivity, fun G h => by
  have := @cov_draw _ _ _ _ _ _ _ T.pack.fΩ _ T.pt.toEmbedding id _ zero_le_one (near_id_any le_rfl) T.pack.op
    (fun ρ a ha => ⟨equivFinOfCardEq ρ.1.2 ⟨a, ha⟩, by simp [st]⟩) _ G h
  rw [one_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  exact @AllButCoins.AllBut.le _ T.pack.fΩ _ _ _ this (le_of_eq (congrArg (· ^ 32) (by norm_num)))⟩
abbrev Ch' := (Fin (696 + 1) → (Fin 16 → K') × (Fin 63 → K')) ×
  ((Fin 3 × Fin 1024 → K) × (Fin (63 + 1) → K) × (Fin 4 × Fin (402 + 1) → K)) × K × T.N0.Th × Last
def Ch := T.Ch'
noncomputable instance : Fintype T.Ch := @Fintype.ofFinite _ (inferInstanceAs (Finite T.Ch'))
noncomputable instance : Inhabited T.Ch := Classical.inhabited_of_nonempty (by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 64))) (n := 32) (by simp)
  obtain ⟨θ, h⟩ := T.N0ok.Th_ne
  exact ⟨(0, 0, 0, ⟨θ, h⟩, ⟨S, hS⟩, 0)⟩)
abbrev Z : Sponge B K (Fin 4) := ⟨68, 32, T.P.p, fun _ => [T.pad], (· / 68), fun n => by omega, Fin.castLE (by norm_num)⟩
abbrev Ms := List B × ℕ × List (Hv T.Z)
/-- A header names each slot and says whether it is void. A message is a text and a place; a digest is (root, depth, position). -/
noncomputable abbrev car : Car where
  Ty := Unit
  Hd := Fin 4 → (Fin 256 → Bool) × Bool
  Sl := Fin 4
  Port := Unit
  Msg := T.Ms
  Cl := K
  Sym := List B
  Salt := Unit
  Chal := T.Ch
  NV := K
  Wit := Unit
  Str := List B
  Hash := Hv T.Z
  Root := T.Ms
  Dig := Hv T.Z × ℕ × ℕ
  Link := Fin 256 → Bool
  K := K
  Word := Fin (63 + 1) × Fin (402 + 1) → K
  finWord := Fintype.ofFinite _
  inhWord := ⟨0⟩
def tx (m : List B) (n : ℕ) : B := m.getD n 0
noncomputable def mP : Fin 4 → Option (Fin 4) → (ℕ → B) →ₗ[B] K[X]
  | 0, some c => po T.κ (316 * c) (315 + 1) | 0, none => po T.κ (316 * 4) (63 + 1)
  | 1, some c => po T.κ (631 * c) (630 + 1) | 1, none => po T.κ (631 * 4) (156 + 1)
  | 2, some c => po T.κ (489 * c) (488 + 1) | 3, none => po T.κ 13 (6 + 1) | _, _ => 0
abbrev Co (K : Type) := (Fin 4 → Fin (63 + 1) → Fin 127 → I × Fin 16 → K) × (E → Fin (63 + 1) → Fin 127 → Fin 1640 → K)
noncomputable abbrev node (p : Co K) (Γ : Fin 4 → List T.car.Rec → T.N0.Gam) : Eight T.car F2 B K' 63 402 where
  J := Fin 16
  I := I
  I1 := Fin 16
  I2 := Fin 63
  A2 := Fin 127
  E := E
  σ := Fin 3 × Fin 1024
  Q := Empty
  N0 := T.N0
  P := T.pack
  nf := 1
  z := T.pts _
  Uf _ := p.2
  np := 31
  pi := ((Function.Embedding.sectL _ 0).trans .inl).trans a2
  fam := 0
  co _ := p.1
  sl := id
  ix a := finProdFinEquiv (T.pt.symm a)
  col s i := tx s (finProdFinEquiv i)
  c1 ρ := ρ.1
  c2 ρ := ρ.2.1
  cK ρ := ρ.2.2.1
  c7 ρ := ρ.2.2.2.1
  c8 ρ := ρ.2.2.2.2
  mg m := po T.κ' 0 (3975 + 1) (tx m.1)
  mP i m c := T.mP i c (tx m.1)
  mJ m := po T.κ 0 (12 + 1) (tx m.1)
  mv m n := el T.κ (8 * n) (tx m.1)
  m8 m := po (fun _ : Fin 1 => 1) 0 (3534 + 1) (tx m.1)
  ev := id
  Γ hd c l := cond (hd c).2 (Γ c l) 0
noncomputable def law : ℕ → Law T.Ch
  | 0 => lawOf (·.1) | 1 => lawOf (·.2.1) | 6 => lawOf (·.2.2.2.1) | 7 => lawOf (·.2.2.2.2) | _ => lawOf (·.2.2.1)
noncomputable def ε : ℕ → ℝ
  | 0 => (T.node 0 0).e1 | 1 => (3 : ℕ) / Fintype.card K | 2 => T.N0.e3 | 3 => T.N0.e4 | 4 => (488 : ℕ) / Fintype.card K
  | 5 => (12 : ℕ) / Fintype.card K | 6 => e7 T.N0 | _ => (5367 / 65536) ^ 32
theorem nodeok (p Γ) : (T.node p Γ).OK T.law T.ε := by
  have d : T.Ch' := (default : T.Ch)
  refine ⟨⟨T.packok, by norm_num⟩, (T.pts _).injective, fun _ b n => by
    funext i t; exact sum_eq_zero fun z _ => if_neg fun h => n ⟨z.1, h.1.symm⟩, ⟨unif_of fun x => ⟨(x, d.2), rfl⟩, unif_of fun x => ⟨(d.1, x, d.2.2), rfl⟩,
    fun i a b => ?_, unif_of fun x => ⟨(d.1, d.2.1, d.2.2.1, x, d.2.2.2.2), rfl⟩,
    unif_of fun x => ⟨(d.1, d.2.1, d.2.2.1, d.2.2.2.1, x), rfl⟩⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    fun i => by unfold ε Eight.e1 NodeRounds.Sys.e3 NodeRounds.Sys.e4 e7; split <;> positivity⟩
  interval_cases i <;> exact unif_of fun x => ⟨(d.1, d.2.1, x, d.2.2.2), rfl⟩
/-- Symbols of the eight texts: tops, g, (P_1, P'), (P_2, P'_2), J, (J', J''), v, g'. The byte format has its own lengths, `ln4`. -/
def len : ℕ → ℕ
  | 0 => 2048 | 1 => 7952 | 2 => 10624 | 3 => 21448 | 4 => 15648 | 5 => 160 | 6 => 13120 | 7 => 3535 | _ => 0
def last : T.car.T → T.Ms
  | .first _ m => m
  | .next _ m => m
def Lens : T.car.T → Prop
  | .first _ m => m.1.length = len 0
  | .next τ m => Lens τ ∧ m.1.length = len (round τ + 1)
def pair (t : ℕ) (x : Hv T.Z × Hv T.Z) : List B := List.ofFn x.1 ++ List.ofFn x.2 ++ List.ofFn (T.tag t)
noncomputable abbrev kit (p : Co K) (Γ : Fin 4 → List T.car.Rec → T.N0.Gam)
    (sl : Fin 4 → List T.car.Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → T.car.Body) : Kit T.car where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  sh := 0
  kind _ := .inr ((T.node p Γ).nd T.law T.ε)
  ℓ _ := 65536
  depth _ := 10
  slots _ := univ
  pick _ _ := 0
  types _ hd c := cond (hd c).2 [()] []
  allowed _ _ := True
  rule _ _ _ _ := True
  fmt _ _ τ _ _ _ _ := T.Lens τ
  nm hd c := (hd c).1
  b := 0
  law _ := T.law
  h := T.Z.H
  encLeaf _ x := x.2 ++ List.ofFn (T.tag 8)
  encNode _ k := T.pair (20 + k)
  cap _ m p o := tx m.1 (32 * (p / 1024) + o)
  D _ i τ := let m := T.last τ
    (rise (fun k x => T.Z.H (T.pair (10 + k) x)) 0 (T.Z.H (m.1 ++ List.ofFn (T.tag i))) m.2.1 m.2.2, m.2.2.length, m.2.1)
  ε _ := T.ε
  Rel _ _ _ _ := True
  w0 := ()
  emb _ := id
  en := id
  ev cl _ := cl
  slice _ _ c l j Ω := sl c l j fun a t => Ω (a, t)
  φ _ _ _ _ _ _ := True
  α := 0
  Ψ := 0
  wb := 0
  W := 1
  W' := 1
end Tow
end LoggedLedger.NarrowNodeRig
