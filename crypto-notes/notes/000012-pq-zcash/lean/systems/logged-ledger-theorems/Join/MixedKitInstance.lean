import Join.NodeInstances
/-! A kit with merge proofs of both sizes: the four-slot one has j = 35 and takes the one-slot one, which has j = 31 and takes groups. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig.Full
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
  WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.WideNodeRig.Rig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow) (x : Fin (4 * 31 + 3) ↪ K)
namespace Mixed
/-- In the slot of j = 31, a header's list four is read as one, and pair as grp. -/
def lst : Ty → Li → Li | .one, .four => .one | .one, .pair => .grp | _, li => li
def k2 : Ty → ℕ | .one => 402 | _ => 454
def vr : Vr 31 ↪ Vr 35 := (Function.Embedding.refl _).sumMap (((Fin.castAddEmb 4).sumMap (.refl _)).sumMap (.refl _))
noncomputable abbrev N := T.toRig.low (C := T.car) x
/-- The challenges of j = 31 are read off those of j = 35. -/
def ch (c : T.Cg) : (N T x).Ch1 K1 :=
  (fun i => ((c.1.2.1 i).1 ∘ Fin.castSucc, (c.1.2.1 i).2), (c.1.2.2.1.1 ∘ vr, c.1.2.2.1.2.1, c.1.2.2.1.2.2 ∘ Fin.castAdd 52), c.1.2.2.2)
theorem ch_onto : Function.Surjective (ch T x) := by
  rintro ⟨a, ⟨b, c, d⟩, e⟩
  choose a' ha using fun i => (Fin.castSucc_injective 8).surjective_comp_right (a i).1
  obtain ⟨b, rfl⟩ := vr.injective.surjective_comp_right b
  obtain ⟨d, rfl⟩ := (Fin.castAdd_injective 403 52).surjective_comp_right d
  let z : T.Cg' := (default : T.Cg)
  exact ⟨((z.1.1, fun i => (a' i, (a i).2), (b, c, d), e), z.2), Prod.ext (funext fun i => Prod.ext (ha i) rfl) rfl⟩
noncomputable def law : Ty → ℕ → Law T.Cg
  | .one, 0 => NarrowNodeRig.lawOf fun c => (ch T x c).1 | .one, 1 => NarrowNodeRig.lawOf fun c => (ch T x c).2.1
  | .one, 2 => NarrowNodeRig.lawOf fun c => (ch T x c).2.2.1 | .one, 3 => NarrowNodeRig.lawOf fun c => (ch T x c).2.2.1.1
  | .one, 4 => NarrowNodeRig.lawOf fun c => (ch T x c).2.2.2.1 | .one, _ => NarrowNodeRig.lawOf fun c => (ch T x c).2.2.2.2
  | id, i => T.law id i
def std : Std T.car :=
  {T.std with lM := fun | .one, i => 2 * (68 * NarrowNodeRig.nb1 (i + 1) - 4) | id, i => T.std.lM id i
              lS := fun | .one => 2 * (68 * 8 - 4) | id => T.std.lS id}
noncomputable def em : ∀ id, (Fin (63 + 1) × Fin (k2 id + 1) → K) → T.car.Word
  | .one => fun f => Function.extend (Prod.map id (Fin.castAdd 52)) f 0 | .four | .grp | .app => id
variable (Γ : Li → List (bytes T.car).Rec → T.N0.Gam) (Δ : Li → List (bytes T.car).Rec → (N T x).N0.Gam)
noncomputable abbrev n1 := (N T x).lone (C := T.car) T.κ1 (ch T x) id fun hd c => Δ (hd.1 c).2.2
noncomputable def kind : ∀ id, Lf (bytes T.car) ⊕ Nd (bytes T.car) 63 (k2 id)
  | .four => .inr ((T.n4 Γ).nd (T.law .four) four.ε) | .one => .inr ((n1 T x Δ).nd (law T x .one) one.ε) | .grp => .inl (T.tp r).lf | .app => .inl T.apLf
noncomputable abbrev S : Kit (bytes T.car) :=
  {T.R0 r with
    rl := fun id hd c => let d := cond (hd.1 c).2.2.low r.dL r.dN
      ⟨0, 0, d.x1 * (63 + 1), d.x2 * (k2 id + 1), d.x3 * ((63 + 1) * (k2 id + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
    types := fun id hd c => (lst id (hd.1 c).2.2).ts
    rule := fun id hd c L => let s := (L.map fun y => T.sum y.id y.hd).sum
      0 < (hd.1 c).2.1 ∧ L.map (·.id) = (lst id (hd.1 c).2.2).ts ∧ s + (s + 31) / 32 ≤ (hd.1 c).2.1
    fmt := fun id _ τ _ _ _ _ => match id with | .four => T.Zs (C := T.car) τ | .one => (N T x).Zs1 (C := T.car) τ | _ => True
    law := law T x}
noncomputable abbrev kit := sizes (C := T.car) (S T r x) k2 (kind T r x Γ Δ) (em T) (S T r x).slice
theorem leaf (id) : (kit T r x Γ Δ).leaf id ↔ id.node = false := by
  cases id
  exacts [iff_of_false Bool.false_ne_true nofun, iff_of_false Bool.false_ne_true nofun, iff_of_true rfl rfl, iff_of_true rfl rfl]
theorem is4 : T.IsFour (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id (Fin.castAdd 4) (std T) (kit T r x Γ Δ) .four :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, by
    rintro ⟨_, hd, st, nv⟩ b rfl
    have e : ∀ c : Fin 4, Fin.ofNat 4 (Fin.castAdd 4 c) = c := by decide
    exact and_congr (and_congr_left' (by rw [if_neg (by exact Bool.false_ne_true)]; rfl)) ⟨fun a c => (congrArg
      ((T.node (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id 0).acc hd _ · _ _ _ _) (e c)).mp (a _ (mem_map_of_mem _ (mem_univ c))), fun a _ m =>
      (mem_map.mp m).elim fun c x => x.2 ▸ (congrArg ((T.node (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id 0).acc hd _ · _ _ _ _) (e c)).mpr (a c)⟩⟩
theorem is1 : (N T x).IsOne (C := T.car) T.κ1 (ch T x) id 0 (std T) (kit T r x Γ Δ) .one :=
  ⟨T.out, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, by
    rintro ⟨_, hd, st, nv⟩ b rfl
    exact and_congr (and_congr_left' (by rw [if_neg (by exact Bool.false_ne_true)]; rfl))
      ⟨fun a => a _ (mem_singleton_self _), fun a _ m => mem_singleton.mp m ▸ a⟩⟩
theorem isG : T.IsLeaf (C := T.car) (std T) (kit T r x Γ Δ) .grp (T.tp r).lf 1024 128 512 Rig.ntG :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem isL : (N T x).IsLeaf (C := T.car) (std T) (kit T r x Γ Δ) .grp ((N T x).tip (C := T.car) (·.2.1) (·.2.2.2) (·, 0) r.e).lf 1024 128 512 NarrowNodeRig.Rig.ntG :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem isA : T.IsLeaf (C := T.car) (std T) (kit T r x Γ Δ) .app T.apLf 16 0 177 Rig.ntA :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
noncomputable abbrev R0 := kit T r x (fun _ _ => 0) fun _ _ => 0
noncomputable def G : T.Grp (C := T.car) (std T) (R := R0 T r x) rfl .grp := Rig.grp (isG T r x _ _)
noncomputable def L : (N T x).Grp (C := T.car) (std T) (R := R0 T r x) rfl .grp := NarrowNodeRig.Rig.grp (isL T r x _ _)
noncomputable def A : T.App (C := T.car) (std T) (R := R0 T r x) rfl T.W .app :=
  Rig.app (isA T r x _ _) T.sz T.s0 T.exQ.choose_spec.2.1 T.exQ.choose_spec.2.2.2 (T.Ap r).prod
def q1 : ∀ j, (((G T r x).one T.r0).lay j).Q ↪ ℕ | ⟨0, _⟩ => Fin.valEmbedding
def q2 : ∀ j, (((G T r x).two (A T r x) T.r0).lay j).Q ↪ ℕ | ⟨0, _⟩ => Fin.valEmbedding | ⟨1, _⟩ => Fin.valEmbedding
def q3 : ∀ j, (((L T r x).one T.r0).lay j).Q ↪ ℕ | ⟨0, _⟩ => Fin.valEmbedding
theorem okG {c b} (o : ((G T r x).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 0 c := T.okG r o
theorem okL {c b} (o : ((L T r x).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 0 c := T.okG r o
theorem okA {c b} (o : ((A T r x).neat rfl).Ok Fin.val c b) : c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP 1 c := T.okA r o
theorem fit1 : ∀ j c b, ((G T r x).neat1 T.r0 j).Ok (q1 T r x j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c
  | ⟨0, _⟩, _, _, o => ⟨two_pos, okG T r x o⟩
theorem fit2 : ∀ j c b, ((G T r x).neat2 (A T r x) T.r0 j).Ok (q2 T r x j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c
  | ⟨0, _⟩, _, _, o => ⟨two_pos, okG T r x o⟩ | ⟨1, _⟩, _, _, o => ⟨one_lt_two, okA T r x o⟩
theorem fit3 : ∀ j c b, ((L T r x).neat1 T.r0 j).Ok (q3 T r x j) c b → j.1 < 2 ∧ c.1 < 3 ∧ c.2.1 < 40 ∧ c.2.2 < 11 ∧ b < nbP j c
  | ⟨0, _⟩, _, _, o => ⟨two_pos, okL T r x o⟩
theorem wide (li : Li) : ∃ γ lay, T.Mix (C := T.car) K1 x (std T) (R0 := R0 T r x) rfl T.r0 T.p li.ts γ lay := by
  cases li
  exacts [⟨_, _, .own .void 0 0⟩, ⟨_, _, .own (.four (is4 T r x _ _)) 0 0⟩, ⟨_, _, .one (is1 T r x _ _) 0 0⟩,
    ⟨_, _, .own (.grp (G T r x) (Kin.cellsW _ _ _ (fit1 T r x)) hintW (Kin.apartW _ _ _ (fit1 T r x))) 0 0⟩,
    ⟨_, _, .own (.pair (G T r x) (A T r x) (Kin.cellsW _ _ _ (fit2 T r x)) hintW (Kin.apartW _ _ _ (fit2 T r x))) 0 0⟩]
theorem narrow (li : Li) : Nonempty ((N T x).Kind (C := T.car) K1 (std T) (R0 := R0 T r x) rfl T.r0 T.p (lst .one li).ts) := by
  have g := NarrowNodeRig.Rig.Kind.grp (K1 := K1) (p := T.p) (L T r x) (Kin.cellsP _ _ _ (fit3 T r x)) hints (Kin.apartP _ _ _ (fit3 T r x))
  cases li
  exacts [⟨.void⟩, ⟨.one (is1 T r x _ _)⟩, ⟨.one (is1 T r x _ _)⟩, ⟨g⟩, ⟨g⟩]
theorem same {y : (bytes T.car).Rec} {b : (bytes T.car).Body} : (framed (R0 T r x) (std T).w).sys.Check y b → (framed (kit T r x Γ Δ) (std T).w).sys.Check y b := by
  obtain ⟨_ | _ | _ | _, hd, st, nv⟩ := y
  exacts [Rig.IsFour.same (C := T.car) (x := ⟨.four, hd, st, nv⟩) (is4 T r x _ _) (is4 T r x Γ Δ) (by dsimp only),
    NarrowNodeRig.Rig.IsOne.same (C := T.car) (x := ⟨.one, hd, st, nv⟩) (is1 T r x _ _) (is1 T r x Γ Δ) (by dsimp only),
    Rig.IsLeaf.check (C := T.car) (x := ⟨.grp, hd, st, nv⟩) (isG T r x _ _) (isG T r x Γ Δ) (by dsimp only) (by dsimp only),
    Rig.IsLeaf.check (C := T.car) (x := ⟨.app, hd, st, nv⟩) (isA T r x _ _) (isA T r x Γ Δ) (by dsimp only) (by dsimp only)]
theorem pi (k : r.Holds) : (kit T r x Γ Δ).Pi T.wt r.a (32 / 33) (2 ^ 14) := by
  have l := leaf T r x Γ Δ
  refine ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => Nat.cast_nonneg _, fun id hd c => ?_, fun _ _ _ => rfl, fun _ hd c L ⟨a, b, z⟩ =>
    ⟨Nat.cast_pos.mpr a, b, le_trans (le_of_eq ?_) (Kit.ceil_rule z a)⟩, fun id hd c n a => ?_, k.wb.2.2.2.2.2.2.1⟩
  · show T.ps r id hd c = _
    simp only [Kit.Low, l, ps]
    cases id <;> cases (hd.1 c).2.2 <;> simp [Li.ts, Li.deep, Ty.node, lst]
  · rw [Nat.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun x _ => ?_)
    simp only [l, Function.comp, sum, wt]
    cases x.id.node <;> simp
  · unfold wt; exact_mod_cast ((a (eq_true_of_ne_false ((l id).not.mp n))).2 c).1
theorem knot4 (m : ∀ li : Li, ∃ lay, T.Mix (C := T.car) K1 x (std T) (R0 := R0 T r x) rfl T.r0 T.p li.ts (Γ li) lay) (u) :
    Knot (C := T.car) K1 T.toRig x (std T) (R0 := R0 T r x) rfl T.r0 T.p (framed (kit T r x Γ Δ) (std T).w) False .four 454 (kind T r x Γ Δ .four) (em T .four) u :=
  Knot.f35 (C := T.car) (T := T.toRig) (S := framed (kit T r x Γ Δ) (std T).w) (id := .four) id id (fun hd c => Γ (hd.1 c).2.2) (·.1.1) (Fin.ofNat 4 ·)
    (fun _ _ => rfl) ⟨rfl, rfl, le_rfl⟩ (T.coins Γ).1 fun hd c _ => (m (hd.1 c).2.2).imp fun _ y => ⟨y, False.elim⟩
theorem knot1 (n : ∀ li : Li, ∃ k : (N T x).Kind (C := T.car) K1 (std T) (R0 := R0 T r x) rfl T.r0 T.p (lst .one li).ts,
      Δ li = (k.tab.keep 0 0).Γ (S := (N T x).NN (N T x).p1) ((N T x).grid (N T x).p1 0) T.κ.linearIndependent) (u) :
    Knot (C := T.car) K1 T.toRig x (std T) (R0 := R0 T r x) rfl T.r0 T.p (framed (kit T r x Γ Δ) (std T).w) False .one 402 (kind T r x Γ Δ .one) (em T .one) u :=
  have t1 := halves (ch_onto T x); have t2 := halves t1.2; have t3 := halves t2.2
  Knot.o31 (C := T.car) (T := T.toRig) (S := framed (kit T r x Γ Δ) (std T).w) (id := .one) (em T .one) id (fun hd c => Δ (hd.1 c).2.2) T.κ1 (ch T x)
    (fun _ _ => rfl) ⟨rfl, rfl, le_rfl⟩ ⟨NarrowNodeRig.unif_of t1.1, NarrowNodeRig.unif_of t2.1, NarrowNodeRig.unif_of t3.1,
      NarrowNodeRig.unif_of (halves t3.1).1, NarrowNodeRig.unif_of (halves t3.2).1, NarrowNodeRig.unif_of (halves t3.2).2⟩
    fun hd c _ => (n (hd.1 c).2.2).imp fun _ y => ⟨0, 0, y, False.elim⟩
theorem both (k : r.Holds) (K0 : 454 + 1 ≤ r.K) : ∃ Γ Δ, Both (C := T.car) K1 T.toRig x (std T) (R0 := R0 T r x) rfl T.r0 T.p
    (framed (kit T r x Γ Δ) (std T).w) k2 (kind T r x Γ Δ) (em T) r T.wt (· = .app) := by
  choose Γ m using wide T r x
  obtain ⟨Δ, n⟩ : ∃ Δ : Li → List (bytes T.car).Rec → (N T x).N0.Gam, ∀ li : Li, ∃ k : (N T x).Kind (C := T.car) K1 (std T) (R0 := R0 T r x) rfl T.r0 T.p
      (lst .one li).ts, Δ li = (k.tab.keep 0 0).Γ (S := (N T x).NN (N T x).p1) ((N T x).grid (N T x).p1 0) T.κ.linearIndependent :=
    ⟨_, fun li => ⟨(narrow T r x li).some, rfl⟩⟩
  have l := leaf T r x Γ Δ
  refine ⟨Γ, Δ, T.cs, fun _ _ => same T r x Γ Δ, ?_, ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, ?_⟩, by simp,
    {pi T r x Γ Δ k with}, fun id hd n a => ?_, fun id hd c => ?_, fun id => le_trans (by cases id <;> decide) K0, rfl, le_rfl, one_pos⟩
  · rintro (_ | _ | _ | _)
    · exact .inr (.inr ⟨rfl, knot4 T r x Γ Δ m _⟩)
    · exact .inr (.inr ⟨rfl, knot1 T r x Γ Δ n _⟩)
    · exact .inl ⟨nofun, T.tp r, KitInstances.ρ0, {T.pay r Γ (fun _ _ _ _ _ _ => T.b0) k with}⟩
    · exact .inr (.inl ⟨rfl, (T.appr r Γ fun _ _ _ _ _ _ => T.b0).imp fun _ a => {a with}⟩)
  · rintro (_ | _ | _ | _)
    exacts [fun _ _ => id, Function.extend_injective (Function.injective_id.prodMap (Fin.castAdd_injective 403 52)) _, fun _ _ => id, fun _ _ => id]
  · have n := eq_true_of_ne_false ((l id).not.mp n)
    obtain ⟨a, b⟩ := a n
    rw [sum, n] at a
    refine ⟨by unfold wt; exact_mod_cast a, fun c _ => ?_⟩
    have := (b c).2
    have l' : ∀ j, (sizes (C := T.car) (framed (kit T r x Γ Δ) (std T).w) k2 (kind T r x Γ Δ) (em T) (S T r x).slice).leaf j ↔ _ := l
    simp only [l', wt]
    revert this
    cases id <;> cases (hd.1 c).2.2 <;> simp +contextual [Li.ts, Li.ok, Ty.node, lst]
  · have o : (cond (hd.1 c).2.2.low r.dL r.dN).OK := by cases (hd.1 c).2.2.low; exacts [k.rd.2, k.rd.1]
    obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := o
    have : k2 id ≤ 454 := by cases id <;> decide
    refine ⟨?_, T.zz_inj (by omega), T.zz_inj (by nlinarith), T.zz_inj (by nlinarith)⟩
    refine (congrArg (Rd.Fits · _ _ hd c) (?_ : _ = cond (hd.1 c).2.2.low r.dL r.dN)).mpr ⟨rfl, rfl, rfl, rfl⟩
    have l' : ∀ j, (sizes (C := T.car) (framed (kit T r x Γ Δ) (std T).w) k2 (kind T r x Γ Δ) (em T) (S T r x).slice).leaf j ↔ _ := l
    simp only [l']; cases id <;> cases (hd.1 c).2.2 <;> simp [Li.ts, Li.low, Ty.node, lst]
theorem met [CharP K 2] (row : r ∈ srows) (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K)) (Γ Δ slice) (n : ℕ) :
    let R := sizes (C := T.car) (S T r x) k2 (kind T r x Γ Δ) (em T) slice
    ∃ (V : Side K) (G : _) (X : Told (framed_is R (std T).w) V.par G) (Θ : Closer K' K K ι (Fin 128) X.toReads G K),
      let g := (X.bare.reading Θ.seals Θ.call).game; (∀ b l, X.typed .grp b l) ∧ X.Fd ≤ 8 * n ∧
      (g.ledgerGame.use.Hyp X.Q n 1 (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) ∧ g.M.law.P g.ledgerGame.ShortCol ≤ 0 := by
  have k := (srows_sealed r row).holds
  intro R
  let W := side T.Pk T.Fk {V with fill := T.std.fill, hm := T.hm} (hB T.sy T.P.p) ek rd
  obtain ⟨q, -⟩ := ok_exists W
  let Z := reads4 T.sy R (std T).w W (fun _ => rfl)
    (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) (fun _ => rfl) (fun _ c => c.elim 0 (·.1))
    (T.σ.pc (C := T.car)) .grp .app (·.2.1) rfl
    (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) (fun _ => rd.apply_symm_apply _) _).2 ⟨w.2.1, w.2.2, e⟩)
    fun _ _ _ _ _ _ _ f => congrArg (parse T.σ.pcw) (f one_lt_two)
  obtain ⟨Θ, -⟩ := typed_types (Z := Z) (k := T.P.kp) (Ty := Empty) 0 0 (bat := nofun) (kind := nofun) (Fit := nofun) nofun T.cs.1 T.p.hL
    (Nat.card_eq_fintype_card.symm.trans T.cι)
  let d0 : Data (fm R (std T).w) := (T.b0, T.b0, none, (([], 0, 0), [], []), 0, [])
  have ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id := fun _ _ _ a b => nomatch a.symm.trans b
  let j : Job W.par := ⟨q, 0, 0, [], [], [], fun _ _ => W.par.k0, fun _ => W.par.k0, fun _ => rd.symm 0⟩
  let G := Θ.wide d0 (@Spec.std _ (inferInstanceAs (Fintype Ty)) (.plain _) Unit none) 0
  exact ⟨W, G, idle Z ap (T.r0, d0.2.2) j G, Θ.closer d0 _ 0, fun _ _ => rfl, (idle_ok Z ap (T.r0, d0.2.2) j G n
    (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1) (k.W0 _) fun c => by cases c <;> exact k.W0 _).imp_right (.imp_right And.left)⟩
end Mixed
end LoggedLedger.WideNodeRig.Full
namespace LoggedLedger.NodeInstances
open TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame WitnessLedger.Real WideNodeRig WideNodeRig.Rig WideNodeRig.Full.Mixed
/-- **All premises of both_parsed and both_mean, with merge proofs of both sizes in one kit**, at the row of 111.1 bits and n = 2^111: idle parties,
a block proof with no item type, one value of the constants. -/
theorem both_mixed : ∃ Γ Δ, let R := sizes (C := W.car) (S W r T.x2) k2 (kind W r T.x2 Γ Δ) (em W)
    Both (C := W.car) g.K1 W.toRig T.x2 (std W) (R0 := R0 W r T.x2) rfl W.r0 W.p (framed (kit W r T.x2 Γ Δ) (std W).w) k2 (kind W r T.x2 Γ Δ) (em W) r W.wt (· = .app) ∧
    (∀ id, (std W).node id = false ↔ (kind W r T.x2 Γ Δ id).isLeft) ∧ ∃ (slice : _) (V : Side g.K) (G : _) (X : Told (framed_is (R slice) (std W).w) V.par G)
      (Θ : Closer g.K' g.K g.K g.ι (Fin 128) X.toReads G g.K), let Y := (X.bare.reading Θ.seals Θ.call).game
      Parsed (C := W.car) g.K1 W.toRig T.x2 (std W) (R0 := R0 W r T.x2) rfl W.r0 W.p (framed (kit W r T.x2 Γ Δ) (std W).w) k2 (kind W r T.x2 Γ Δ) (em W) slice ∧
      ((2 ^ 111 : ℕ) : ℝ) ^ 10 ≤ 2 ^ r.bits ∧ (1 : ℝ) ≤ 2 ^ 46 ∧ X.Fd ≤ 8 * 2 ^ 111 ∧ (Y.ledgerGame.use.Hyp X.Q (2 ^ 111) 1 (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) ∧
      Y.M.law.P Y.ledgerGame.ShortCol ≤ 0 ∧ Mean (C := bytes W.car) (R := fun _ => framed (R slice) (std W).w) r (r.W r.cm) 1 (2 ^ 111) (Law.uniform Unit)
        (fun _ => Y) (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) fun _ => .refl Bool := by
  obtain ⟨Γ, Δ, b⟩ := both W r T.x2 holds (by decide)
  obtain ⟨slice, s⟩ := b.parsed
  replace s := fun id => (s id).imp_left And.right
  obtain ⟨V, G, X, Θ, -, f, w, c⟩ := met W r T.x2 row V g.ek g.rd Γ Δ slice (2 ^ 111)
  exact ⟨Γ, Δ, b, fun id => (leaf W r T.x2 Γ Δ id).symm, slice, V, G, X, Θ, s,
    by rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide), by norm_num, f, w, c, Mean.of (C := bytes W.car) (srows_sealed r row)
    (fun _ => b.built_of (bytesB W.sy W.P.p (std W) (R0 W r T.x2) rfl) s) (fun _ => w) fun _ => c.trans (by positivity)⟩
/-- In that kit a four-slot header (j = 35) may take a one-slot merge proof (j = 31) whose slot lists a group, and such a proof passes Check. -/
theorem mixed_nests (Γ Δ sl) : let R := framed (sizes (C := W.car) (S W r T.x2) k2 (kind W r T.x2 Γ Δ) (em W) sl) (std W).w
    ∃ hd x b, R.allowed .four hd ∧ R.rule .four hd 0 [x] ∧ x.id = .one ∧ R.allowed .one x.hd ∧ R.types .one x.hd 0 = [.grp] ∧ R.sys.Check x b := by
  obtain ⟨_, -, -, -, c1⟩ := T.slots r 0 0
  obtain ⟨p, gp⟩ := T.pair r
  obtain ⟨w, z, e⟩ := c1 _ _ gp
  obtain ⟨⟨_, _, st, nv⟩, b, ⟨⟩, ⟨⟩, -, -, -, -, k, -⟩ := (is1 W r T.x2 Γ Δ).proves W.sp.2 (fun _ _ => id) id (fun _ => rfl)
    (fun _ => (default, 8, .grp), W.r0.hd.2) _ w z e fun _ _ _ => default
  refine ⟨(fun _ => (default, 9, .one), W.r0.hd.2), _, b, fun _ => ⟨?_, fun _ => ⟨by norm_num, le_rfl⟩⟩, ⟨by norm_num, rfl, ?_⟩, rfl,
    fun _ => ⟨?_, fun _ => ⟨by norm_num, le_rfl⟩⟩, rfl, k⟩ <;> simp [Full.sum, Ty.node, Ty.slots]
#print axioms both_mixed
#print axioms mixed_nests
end LoggedLedger.NodeInstances
