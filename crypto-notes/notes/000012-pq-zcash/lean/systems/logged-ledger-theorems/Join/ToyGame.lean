import Join.BlockTests
import Ledger.Toy
/-! Non-vacuity of the block game. A toy ring spend is mined: group 0 and its approval stand in the live slot of a node, with a head;
group 1 and its approval are a full item. h is injective, proofs show one column, ports and witnesses are named by a bit. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger WitnessLedger.Par
namespace Prog
variable {Q Md Ans Gb O : Type} [Fintype Ans] [Fintype Gb] (fl : Q × Md → Law (Gb × Ans))
def Ends (A : O → Prop) : Prog Q Md Ans Gb O → Prop
  | done o => A o
  | ask _ nx => ∀ a, Ends A (nx a)
  | _ => False
theorem ends {A : O → Prop} {p : Prog Q Md Ans Gb O} (h : p.Ends A) : ∀ tb H, A ((tree fl p tb).2 H).2 := by
  induction p with
  | done => exact fun _ _ => h
  | ask q nx ih =>
    intro tb
    show (fun c : Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × O => ∀ H, A (c.2 H).2) (Option.elim (tb q.1) _ _)
    cases tb q.1
    exacts [by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> exact ih _ (h _) _ _, ih _ (h _) _]
  | _ => exact h.elim
def Sure (A : List (Q × Ans) → O → Prop) : Prog Q Md Ans Gb O → List (Q × Ans) → Prop
  | done o, L => A L o
  | ask q nx, L => ∀ a, Sure A (nx (none, a)) ((q.1, a) :: L)
  | _, _ => False
theorem sure (Or : Oracle (Q × Md) Ans) (g : ∀ q, Or.γ q = 1) {A} {p : Prog Q Md Ans Gb O} : ∀ {L} (tb : Table Q Ans Gb), p.Sure A L →
    (∀ q a, tb q = some a → a.1 = none) → (∀ e ∈ L, tb e.1 = some (none, e.2)) → (Tree.law Or _).P (fun H =>
      ∃ L, (∀ e ∈ L, ((tree fl p tb).2 H).1 e.1 = some (none, e.2)) ∧ A L ((tree fl p tb).2 H).2) = 1 := by
  induction p with
  | done => exact fun _ h _ x => (Law.E_congr _ fun _ => ind_pos ⟨_, x, h⟩).trans (Law.E_const _ 1)
  | ask q nx ih =>
    intro L tb h z x
    show (fun c : Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × O => (Tree.law Or _).P (fun H =>
      ∃ L, (∀ e ∈ L, (c.2 H).1 e.1 = some (none, e.2)) ∧ A L (c.2 H).2) = 1) (Option.elim (tb q.1) _ _)
    cases e : tb q.1 with
    | some a =>
      obtain ⟨_, a⟩ := a
      cases z _ _ e
      exact ih _ tb (h a) z (List.forall_mem_cons.mpr ⟨e, x⟩)
    | none =>
      refine (Tree.E_sample _ _).trans (Eq.trans (by rw [g, sub_self, zero_mul, zero_add, one_mul])
        ((sum_congr rfl fun a _ => congrArg _ ?_).trans (Law.E_const _ 1)))
      refine ih _ (Function.update tb q.1 (some (none, a))) (h a) (fun q' b u => ?_) (List.forall_mem_cons.mpr ⟨by simp, fun y hy => ?_⟩)
      · rw [Function.update_apply] at u; split_ifs at u; exacts [Option.some.inj u ▸ rfl, z _ _ u]
      · rw [Function.update_of_ne fun c => by simpa [c, e] using x y hy]; exact x y hy
  | _ => exact fun _ h => h.elim
end Prog
/-- Queries of at most c fields give at most c n fields at a fork. -/
theorem Run.flds_card {S : Sys} (R : Run S) {c n} (h : R.p.Asks (fun q => #{k | S.Field k q.1} ≤ c) n) (s) : #(R.flds s) ≤ n * c := by
  obtain ⟨x⟩ : Nonempty (Σ a, (R.t.sub s a).Run) := not_isEmpty_iff.mp fun _ => by simpa using (Tree.fresh S.oracle R.t s).total
  obtain ⟨a, b⟩ := (R.p.good R.fl _ (R.t.graft s x.1 x.2)).2 _ _ h
  have m := R.t.mem_log_graft s x.1 x.2
  refine (card_le_card (t := (R.t.log (R.t.graft s x.1 x.2)).toFinset.biUnion fun e => {k | S.Field k (R.t.qry e.1).1})
    fun k hk => mem_biUnion.mpr ?_).trans ((card_biUnion_le_card_mul _ _ _ fun e he => b _ (List.mem_map_of_mem
      (List.mem_toFinset.mp he))).trans (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans ((R.t.log_length _).trans a))))
  rcases (mem_filter.mp hk).2 with u | ⟨e, he, u⟩
  exacts [⟨_, List.mem_toFinset.mpr m, mem_filter.mpr ⟨mem_univ _, u⟩⟩,
    ⟨e, List.mem_toFinset.mpr (R.t.past_sub _ _ m he), mem_filter.mpr ⟨mem_univ _, u⟩⟩]
theorem no_found {A B : Type} {g : A → B} (h : Function.Injective g) (l) : ¬ Found g l := fun ⟨_, _, c⟩ => c.1 (h c.2)
theorem app {α : Type} {a b c : List α} (h : a ⊆ b) : a ++ c ⊆ b ++ c :=
  List.append_subset.mpr ⟨List.subset_append_of_subset_left _ h, List.subset_append_right _ _⟩
theorem accept {W} {P : Par W} {δ} {u : St P × Trail P} {t ch ms b n ev} (h : Inv δ u ∧ u.1.len = t ∧ u.2.1.map (·.1) = ch ∧ u.2.2 = ms)
    (v : Valid (t + 1) (ch ++ block t b) (ms ++ minted t n)) (e : ev (b.map (stmt (ch ++ block t b) (ms ++ minted t n))) = true) :
    let u' := trailStep δ u (.apply b n ev)
    Inv δ u' ∧ u'.1.len = t + 1 ∧ u'.2.1.map (·.1) = ch ++ block t b ∧ u'.2.2 = ms ++ minted t n := by
  obtain ⟨I, rfl, rfl, rfl⟩ := h
  refine ⟨I.step _, ?_⟩
  obtain ⟨⟨s, xs⟩, hs⟩ := Option.isSome_iff_exists.mp ((I.1.apply b n).2 v)
  obtain ⟨-, rfl, e2, -⟩ := (I.1.apply b n).1 _ hs
  simp only [trailStep, hs, if_pos e]
  exact ⟨e2, by rw [List.map_append, List.map_fst_zip (by simp [block])], trivial⟩
theorem accept0 {W} {P : Par W} {δ ms ev} (e : ev [] = true) (n) : ∀ {u : St P × Trail P} {t}, (∀ s < t + n, Valid (s + 1) [] ms) →
    Inv δ u ∧ u.1.len = t ∧ u.2.1.map (·.1) = [] ∧ u.2.2 = ms → let u' := (List.replicate n (.apply [] [] ev)).foldl (trailStep δ) u
    Inv δ u' ∧ u'.1.len = t + n ∧ u'.2.1.map (·.1) = [] ∧ u'.2.2 = ms := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro u t v h
    have := accept (b := []) (n := []) (ev := ev) h (by simpa [block, minted] using v t (by omega)) e
    simp only [block, minted, List.map_nil, List.zipIdx_nil, List.append_nil] at this
    simpa only [Nat.add_assoc, Nat.add_comm 1 n, List.replicate_succ, List.foldl_cons] using ih (fun s hs => v s (by omega)) this

namespace ToyGame
open WitnessLedger.Toy WitnessLedger.Toy.Tm
variable (K Lk : Type) [Field K] [Fintype K] [Fintype Lk] [Inhabited Lk]
noncomputable def w0 := (wits 0 (by decide)).choose
noncomputable def w1 := (wits 1 (by decide)).choose
/-- Types: some true a group, some false an approval, none the node. -/
noncomputable abbrev car : Car where
  Ty := Option Bool
  Hd := P.Stmt × ℕ × ℕ × Lk
  Sl := Unit
  Port := Bool × (ℕ × ℕ) × Option Unit
  Msg := Unit
  Cl := K
  Sym := K
  Salt := Unit
  Chal := K × K
  NV := K → Prop
  Wit := P.Wit
  Str := Tm
  Hash := Tm
  Root := Tm
  Dig := Tm
  Link := Lk
  K := K
  Word := K
  inhSym := ⟨0⟩
  inhChal := ⟨0⟩
  inhWord := ⟨0⟩
variable {K Lk}
noncomputable def body (y : (car K Lk).Port) (x : K) : (car K Lk).Body :=
  ⟨y, z (Fintype.equivFin K x), fun _ => (), fun _ => x, fun _ => (), fun _ => []⟩
def D : (car K Lk).T → Tm
  | .first y r => c (z y.1.toNat) (c (c (z y.2.1.1) (z y.2.1.2)) r)
  | .next _ _ => z 0
def pts (o : Bool) := r.ports (90 + ·) 6 o.toNat
def Rl (id : Option Bool) (hd : (car K Lk).Hd) (y : (car K Lk).Port) (w : P.Wit) : Prop :=
  if id = some true then Rel hd.1 hd.2.2.1 (pts y.1) y.2.1 w ∧ w.Rng hd.1.f else Appr (P := P) y.2.1
noncomputable def dec (x : K) : P.Wit := if x = 0 then w0 else w1
def Vf (p : (car K Lk).Pre) (nv : Unit → K → Prop) : Prop := p.τ.port.2.2 = p.id.map (fun _ => ()) ∧
  if p.id ≠ none then Rl p.id p.hd p.τ.port (dec (p.f 0)) else ∃ e, p.past.head? = some e ∧ p.cl = e.ρ.1 * p.f 0 * e.ρ.2 ∧ nv () (p.f 0)
def Chk (r : (car K Lk).Rec) (y : (car K Lk).Port) (x : K) : Prop :=
  (∀ i ≤ 1, (r.st i).d = D ((body (Lk := Lk) y x).τ i)) ∧ Vf (r.pre ((body y x).τ 1) (fun _ => x) 1) r.nv
abbrev y0 : Bool × (ℕ × ℕ) × Option Unit := (false, (0, 14), some ())
abbrev y1 : Bool × (ℕ × ℕ) × Option Unit := (true, (1, 10), some ())
variable (K Lk)
noncomputable abbrev sys (W : ℝ) : Sys where
  toCar := car K Lk
  leaf id := id ≠ none
  last _ := 1
  ℓ _ := 1
  t _ := 1
  io _ := 0
  v _ := 1
  e _ := 0
  depth _ := 0
  slots _ := {()}
  pick _ _ := ()
  types _ _ _ := [some true, some false]
  allowed _ _ := True
  rule _ _ _ R := ∀ r ∈ R, r.id ≠ none
  nm hd _ := hd.2.2.2
  b _ _ := 0
  law _ _ := Law.uniform _
  pos _ _ := {0}
  V p nv _ := Vf p nv
  Nat _ _ _ R _ Ω := ∀ r ∈ R, Chk r y0 Ω
  h := id
  encLeaf _ x := z (Fintype.equivFin K x.2)
  encNode _ _ x := c x.1 x.2
  cap _ rt _ := rt
  D _ _ := D
  ε _ _ := 0
  B _ _ _ _ := False
  Rel := Rl
  Dec _ _ _ _ _ ps := dec (ps.head?.elim 0 (·.2))
  rp _ _ _ := ⟨0, 0, 1, 1, 1, 6, 6, 6, 0, 0, 0⟩
  pt _ _ _ ρ := (fun _ => ρ.1, fun _ => ρ.2)
  rest _ _ _ _ := 0
  side _ _ _ _ := 0
  mat _ _ _ Ω _ := Ω
  emb _ _ _ m := m (0, 0)
  ev cl _ := cl
  Ω p _ _ := p.f 0
  slice _ _ _ _ _ := body y0
  φ _ _ _ _ _ _ := True
  α _ _ _ := 1
  wn _ _ _ := 2
  wb := 2
  W := W
  W' := W
variable (W : ℝ)
noncomputable abbrev fm : Fmt (sys K Lk W) where
  Cut := Tm; Kd := Unit; Out := Bool; Inn := ℕ × ℕ; Key := Unit; Core := Tm; Rw := Tm; Text := Unit; Mw := Unit; Nu := Unit
  cls _ := ()
  cut _ := id
  nd _ _ _ x := c x.1.1 x.1.2
  nd_inj _ _ _ _ _ e := Prod.ext (Prod.ext (Tm.c.inj e).1 (Tm.c.inj e).2) rfl
  pt := id
  pt_inj _ _ := id
  rt r := ((), r, 0, [])
  rt_inj _ _ e := (Prod.mk.inj (Prod.mk.inj e).2).1
  msg _ := ((), 0, [])
  msg_inj _ _ _ := rfl
  f0 _ _ := True
  fR _ _ := True
  fM _ _ _ := True
  R _ x := c (c (z x.1.1) (z x.1.2)) x.2
  Rc _ _ := []
  R_bd _ := bd_inj _ _ fun _ _ _ _ e => by simpa [Prod.ext_iff] using e
  Mh _ _ := id
  Mc _ _ _ := []
  M_bd _ _ := bd_inj _ _ fun _ _ _ _ => id
  e0 _ _ x := c (z x.2.1.toNat) x.2.2
  e0_inj := by rintro - - ⟨_, _ | _, _⟩ ⟨_, _ | _, _⟩ <;> simp
  e1 _ _ _ := z 0
  e1_inj _ _ _ _ _ _ _ := rfl
  dig _ _ d := (d, 0, 0)
abbrev An := Lk × K × K
variable {K Lk}
def x0 : P.Stmt := stmt V.ch V.ms f
noncomputable def mk (id : Option Bool) (g : ℕ) (l : Lk) (y : (car K Lk).Port) (x : K) (nv : K → Prop) (a : An K Lk × An K Lk) :
    (car K Lk).Rec := ⟨id, (x0, P.tid x0.f.sd, g, l), fun i => if i = 1 then ⟨z 0, a.1.2.1 * x * a.1.2.2, a.2.1, a.2.2⟩
      else ⟨D ((body (Lk := Lk) y x).τ 0), 0, a.1.1, a.1.2⟩, fun _ => nv⟩
noncomputable def r0 (b : Bool) := mk (K := K) (Lk := Lk) (some b) 0 default y0 0 fun _ => True
noncomputable def r1 (b : Bool) := mk (K := K) (Lk := Lk) (some b) 1 default y1 1 fun _ => True
noncomputable def rN (a b) (n : An K Lk) := mk none 0 n.1 default (0 : K) fun Ω => ∀ r ∈ [r0 (K := K) (Lk := Lk) true a, r0 false b], Chk r y0 Ω
def oL (r : (car K Lk).Rec) : (car K Lk).Occ := .mk r (fun _ => some 0) fun _ j => j.elim0
def oN (n r a : (car K Lk).Rec) : (car K Lk).Occ := .mk n (fun _ => some 2) fun _ => ![oL r, oL a]
noncomputable def blk (a b d e : An K Lk × An K Lk) (n : An K Lk) (u : An K Lk × An K Lk) : Blk (fm K Lk W) P := ⟨[f], [], [.top (oN (rN a b n u) (r0 true a) (r0 false b), body default 0),
  .head (r0 true a) ((fm K Lk W).hd (some true) y0 (body (K := K) (Lk := Lk) y0 0).rt),
  .full (oL (r1 true d), body y1 1) (some (oL (r1 false e), body y1 1))], true⟩
noncomputable def out (B : Blk (fm K Lk W) P) : Out (fm K Lk W) P :=
  ⟨some ⟨[], mint, [], true⟩ :: (List.replicate 7 (some ⟨[], [], [], true⟩) ++ [some B]), V.lg, [o0], [], [φ],
    ⟨{r with n := 0}, 0, 0, [], [], [], 0, 0, 0⟩, fun _ => False, [], False⟩
variable (K Lk) in
abbrev Pg := Prog (car K Lk).Qry (Option (K × K)) (An K Lk) Unit (Out (fm K Lk W) P)
variable {W}
/-- All that is used of the program. -/
structure Fine (p : Pg K Lk W) : Prop where
  asks : p.Asks (fun q => q.2 = none ∧ #{k | (sys K Lk W).Field k q.1} ≤ 2) 11
  shape : p.Ends fun o => ∃ a b d e n u, o = out W (blk W a b d e n u)
  good : p.Sure (fun L o => ∃ a b d e n u, o = out W (blk W a b d e n u) ∧
    ∀ y ∈ (blk W a b d e n u).shown, Acc (S := sys K Lk W) (L.map fun e => ((e.1, none), e.2)) y.1) []
end ToyGame
end LoggedLedger
