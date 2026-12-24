import Join.SheafStubBound
import Join.SealClosing
import PayingToy.TableProgramLogic
/-! A leaf prover that grinds: all rounds asked, zero bits, good coins. Budgets of Flat.Hyp for any program. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger Prog
variable {S : Sys}
def Tm.sz {L : Type} : Tm L → ℕ
  | .c0 _ => 1
  | .c1 _ a => a.sz + 1
  | .c2 _ a b => a.sz + (b.sz + 1)
theorem Tm.sz_map {L L' : Type} (f : L → L') (t : Tm L) : (t.map f).sz = t.sz := by
  induction t <;> simp only [Tm.map, Tm.sz, *]
section
variable (id : S.Ty) (hd : S.Hd) (nv : S.Sl → S.NV) (msg : List S.Step → ℕ → S.Dig × S.Cl) (N : ℕ)
/-- r was made with digests and clear parts msg, from earlier rounds and a nonce below N. -/
def Made (r : S.Rec) : Prop := (r.id = id ∧ r.hd = hd ∧ r.nv = nv) ∧ (∀ i, S.last id < i → r.st i = r.st 0) ∧
  ∀ i ≤ S.last id, ∃ ν < N, ((r.st i).d, (r.st i).cl) = msg (r.past i) ν
theorem Made.finite : {r | Made id hd nv msg N r}.Finite := by
  have : ∀ n ≤ S.last id + 1, ((·.past n) '' {r | Made id hd nv msg N r}).Finite := fun n => by
    induction n with
    | zero => exact fun _ => (Set.finite_singleton []).subset (by rintro _ ⟨_, _, rfl⟩; rfl)
    | succ n ih =>
      intro l
      refine (((ih (by omega)).prod (Set.finite_univ (α := Fin N × S.Link × S.Chal))).image fun z =>
        (⟨(msg z.1 z.2.1).1, (msg z.1 z.2.1).2, z.2.2.1, z.2.2.2⟩ : S.Step) :: z.1).subset ?_
      rintro _ ⟨r, h, rfl⟩
      obtain ⟨ν, a, e⟩ := h.2.2 n (by omega)
      exact ⟨(r.past n, ⟨ν, a⟩, (r.st n).lk, (r.st n).ρ), ⟨⟨r, h, rfl⟩, trivial⟩, by dsimp only; rw [← e]; rfl⟩
  refine (this _ le_rfl).of_finite_image ?_
  rintro ⟨_, _, s, _⟩ ⟨⟨rfl, rfl, rfl⟩, a, -⟩ ⟨_, _, t, _⟩ ⟨⟨rfl, rfl, rfl⟩, b, -⟩ e
  have k := Bind.past_st e
  refine congrArg (Rec.mk _ _ · _) (funext fun i => (Nat.lt_or_ge _ i).elim (fun l => (a i l).trans ((k 0 (Nat.succ_pos _)).trans (b i l).symm))
    fun l => k i (Nat.lt_succ_of_le l))
end
namespace Spec
variable {Z : Spec S}
section
variable {tr tb : Z.calls.Tab} {U} (e : Wp.Ext U tr tb)
include e
theorem gr_le (w k) (h : Z.calls.gr tr w k) (_ : True) : Z.calls.gr tb w k ∧ ∀ k' ∈ Z.flds w, True :=
  ⟨h.imp fun _ x => ⟨e.1 _ _ x.1, x.2⟩, fun _ _ => trivial⟩
theorem Ev.grow {t k} (h : Z.Ev (Z.calls.gr tr) t k) : Z.Ev (Z.calls.gr tb) t k := h.reach (s := fun _ => True) (gr_le e) trivial
theorem Tru.grow {hd} (h : Z.Tru (Z.calls.gr tr) hd) : Z.Tru (Z.calls.gr tb) hd := h.reach (s := fun _ => True) (gr_le e) fun _ _ => trivial
theorem Asked.grow {r} (h : Z.Asked tr r) : Z.Asked tb r := ⟨h.1, fun i l => by
  obtain ⟨w, a, c, x, y⟩ := h.2 i l
  refine ⟨w, a, ?_, e.1 _ _ x, y⟩
  cases c with
  | l0 p q t => exact .l0 p (q.grow e) (t.grow e)
  | l1 p q => exact .l1 p (q.grow e)
  | n0 p q t => exact .n0 p (q.grow e) (t.reach (s := fun _ => True) (gr_le e) fun _ _ => trivial)
  | n1 p t => exact .n1 p (t.reach (s := fun _ => True) (gr_le e) fun _ _ => trivial)⟩
end
variable (Z)
def IsCon (w : Z.W) : Prop := ∃ l ks, ks.length ≤ 2 ∧ w = .con l ks
theorem ev_reach (t : Tm Z.Lb) : ∀ tr : Z.calls.Tab, Wp.Reach (fun _ => Z.μ) Z.IsCon tr t.sz 0 fun tb => ∃ k, Z.Ev (Z.calls.gr tb) t k := by
  induction t with
  | c0 l => exact fun tr => .ask (.con l []) ⟨_, _, by simp, rfl⟩ le_rfl fun _ a _ y => .here ⟨_, .c0 ⟨a, y, rfl⟩⟩
  | c1 l _ i => exact fun tr => ((i tr).bind (fun _ h => h) le_rfl fun _ _ ⟨x, p⟩ => .ask (.con l [x]) ⟨_, _, by simp, rfl⟩ le_rfl fun _ a u y =>
      .here ⟨_, .c1 (p.grow u) ⟨a, y, rfl⟩⟩).le le_rfl (by simp)
  | c2 l _ _ i j => exact fun tr => ((i tr).bind (fun _ h => h) (by simp) fun t _ ⟨x, p⟩ => (j t).bind (fun _ h => h) le_rfl fun _ v ⟨x', q⟩ =>
      .ask (.con l [x, x']) ⟨_, _, by simp, rfl⟩ le_rfl fun _ a u y => .here ⟨_, .c2 ((p.grow v).grow u) (q.grow u) ⟨a, y, rfl⟩⟩).le le_rfl (by simp)
theorem good_coin {id i} (l : i ≤ S.last id) {b} (hb : S.b id i ≤ b) {E : S.Chal → Prop} (h : 1 / 2 ≤ (S.law id i).P E) :
    1 / 2 ^ (b + 1) ≤ Z.μ.P fun a => ∃ ρ, Z.par id i a = some ρ ∧ E ρ := by
  have c := Z.coins id i l fun x => ind (∃ y, x = some y ∧ E y.2)
  rw [ind_neg (by simp), mul_zero, zero_add, Law.E_prod, Law.E_congr _ (g := fun _ => (S.law id i).P E) fun k => Law.E_congr _ fun ρ => by simp,
    Law.E_const] at c
  refine le_trans ?_ (c.ge.trans (Law.E_mono _ fun a => ind_mono fun ⟨y, p, q⟩ => ?_))
  · rw [pow_succ, ← one_div_mul_one_div, one_div_pow]
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hb)) h (by norm_num) (by positivity)
  · obtain ⟨ρ, x, rfl⟩ := Option.map_eq_some_iff.1 p
    exact ⟨ρ, x, q⟩
/-- The calls of a leaf with header hd whose digest and clear part lie in own. -/
def IsLeaf (hd : S.Hd) (own : S.Dig × S.Cl → Prop) (n : ℕ) (w : Z.W) : Prop :=
  ∃ k i p d cl, i < n ∧ (∀ h, p = .inl h → h = Z.sh hd) ∧ own (d, cl) ∧ w = .leaf k i p d cl
variable {id : S.Ty} (lf : S.leaf id) (hd : S.Hd) (nv : S.Sl → S.NV) (msg : List S.Step → ℕ → S.Dig × S.Cl) {b j : ℕ} (hb : ∀ i ≤ S.last id, S.b id i ≤ b)
  (inj : ∀ l, ∀ ν < 2 ^ (b + 1 + j), ∀ ν' < 2 ^ (b + 1 + j), msg l ν = msg l ν' → ν = ν') {own : S.Dig × S.Cl → Prop} (ow : ∀ l ν, own (msg l ν))
  {E : List S.Step → S.Chal → Prop} (hE : ∀ l : List S.Step, l.length ≤ S.last id → 1 / 2 ≤ (S.law id l.length).P (E l))
include lf hb inj ow hE
/-- **The leaf prover**, from any table that holds the header's digests and no leaf call in own. -/
theorem leaf_reach (tr : Z.calls.Tab) (tu : Z.Tru (Z.calls.gr tr) hd) (fr : ∀ k i p d cl, own (d, cl) → tr (.leaf k i p d cl) = none) :
    Wp.Reach (fun _ => Z.μ) (fun w => Z.IsCon w ∨ Z.IsLeaf hd own (S.last id + 1) w) tr ((Z.ty id).sz + (S.last id + 1) * 2 ^ (b + 1 + j))
      ((S.last id + 1 : ℕ) / 2 ^ j) fun tb => ∃ r, Made id hd nv msg (2 ^ (b + 1 + j)) r ∧ (∀ i ≤ S.last id, E (r.past i) (r.st i).ρ) ∧ Z.Asked tb r := by
  refine ((Z.ev_reach (Z.ty id) tr).bind (fun _ => .inl) (by positivity) fun t0 g0 ⟨k, ek⟩ => ?_).le le_rfl (zero_add _).le
  have f0 : ∀ i p d cl, own (d, cl) → t0 (.leaf k i p d cl) = none := fun _ _ _ _ o => (g0.2 _ fun ⟨_, _, _, e⟩ => nomatch e).trans (fr _ _ _ _ _ o)
  let R := fun st : ℕ → S.Step => (⟨id, hd, st, nv⟩ : S.Rec)
  let pv := fun l : List S.Step => l.head?.elim (Sum.inl (Z.sh hd)) fun s => Sum.inr s.lk
  let Rd := fun (tb : Z.calls.Tab) (l : List S.Step) (s : S.Step) => (∃ ν < 2 ^ (b + 1 + j), (s.d, s.cl) = msg l ν) ∧ E l s.ρ ∧
    ∃ a, tb (.leaf k l.length (pv l) s.d s.cl) = some a ∧ Z.lk a = s.lk ∧ Z.par id l.length a = some s.ρ
  have : ∀ n ≤ S.last id + 1, Wp.Reach (fun _ => Z.μ) (Z.IsLeaf hd own n) t0 (n * 2 ^ (b + 1 + j)) (n / 2 ^ j)
      fun tb => ∃ st, ∀ i < n, Rd tb ((R st).past i) (st i) := fun n => by
    induction n with
    | zero => exact fun _ => (Wp.Reach.here ⟨fun _ => ⟨(msg [] 0).1, (msg [] 0).2, k, default⟩, nofun⟩).le (Nat.zero_le _) (by simp)
    | succ n ih =>
      intro l
      refine ((ih (by omega)).bind (fun _ ⟨_, _, _, _, _, x, y⟩ => ⟨_, _, _, _, _, by omega, y⟩) (by positivity) fun t1 g1 ⟨st, h⟩ =>
        (Wp.Reach.grind (b + 1) j (fun ν => Wq.leaf k n (pv ((R st).past n)) (msg ((R st).past n) ν).1 (msg ((R st).past n) ν).2)
          (fun _ a => ∃ ρ, Z.par id n a = some ρ ∧ E ((R st).past n) ρ) (fun ν x ν' y e => inj _ ν x ν' y
          (Prod.ext (Wq.leaf.inj e).2.2.2.1 (Wq.leaf.inj e).2.2.2.2)) (fun ν _ => (g1.2 _ fun ⟨_, _, _, _, _, x, _, _, e⟩ =>
            x.ne' (Wq.leaf.inj e).2.1).trans (f0 _ _ _ _ (ow _ _))) fun _ _ => Z.good_coin (by omega) (hb n (by omega)) (by
              have := hE ((R st).past n) (by rw [Rec.past_length]; omega); rwa [Rec.past_length] at this)).mono
          (fun _ ⟨ν, _, e⟩ => ⟨_, _, _, _, _, n.lt_succ_self, ?_, ow _ _, e⟩) le_rfl le_rfl fun t2 g2 ⟨ν, x, a, y, ρ, z, u⟩ => ?_).le
        (Nat.succ_mul _ _).ge (by push_cast; rw [add_div])
      · intro h e; cases n <;> cases e; rfl
      · let st' := Function.update st n ⟨(msg ((R st).past n) ν).1, (msg ((R st).past n) ν).2, Z.lk a, ρ⟩
        have p : ∀ i ≤ n, (R st').past i = (R st).past i := fun i q => Rec.past_eq fun m o => Function.update_of_ne (by omega) _ _
        refine ⟨st', fun i q => ?_⟩
        rw [p i (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 q with q | rfl
        · rw [show st' i = st i from Function.update_of_ne q.ne _ _]
          exact (h i q).imp_right (.imp_right (.imp fun _ => .imp_left (g2.1 _ _)))
        · rw [show st' i = _ from Function.update_self ..]
          exact ⟨⟨ν, x, rfl⟩, u, a, by rw [Rec.past_length]; exact y, rfl, by rw [Rec.past_length]; exact z⟩
  refine (this _ le_rfl).mono (fun _ => .inr) le_rfl le_rfl fun tb g ⟨st, h⟩ => ?_
  let st' := fun i => if i ≤ S.last id then st i else st 0
  have s : ∀ i ≤ S.last id, st' i = st i := fun i q => if_pos q
  have h' : ∀ i ≤ S.last id, Rd tb ((R st').past i) (st' i) := fun i q => by
    rw [s i q, show (R st').past i = (R st).past i from Rec.past_eq fun m o => s m (by omega)]
    exact h i (by omega)
  have u : ∀ i, S.last id < i → st' i = st' 0 := fun i q => (if_neg q.not_ge).trans (s 0 (Nat.zero_le _)).symm
  refine ⟨R st', ⟨⟨rfl, rfl, rfl⟩, u, fun i q => (h' i q).1⟩, fun i q => (h' i q).2.1, u, fun i q => ?_⟩
  obtain ⟨a, x, y⟩ := (h' i q).2.2
  rw [Rec.past_length] at x y
  refine ⟨_, a, ?_, x, y⟩
  cases i
  exacts [.l0 lf (ek.grow g) ((tu.grow g0).grow g), .l1 lf (ek.grow g)]
end Spec
/-- A leaf record as a tree. -/
noncomputable def leafOcc (r : S.Rec) : S.Occ := .mk r (fun c => if c = S.pick r.id r.nv then some 0 else none) fun c j =>
  absurd j.2 (by split_ifs <;> exact Nat.not_lt_zero _)
theorem Spec.Asked.v7 {Z : Spec S} {tr r} (h : Z.Asked tr r) (lf : S.leaf r.id) (s : S.pick r.id r.nv ∈ S.slots r.id) (al : S.allowed r.id r.hd) :
    Z.V7 tr (leafOcc r) := by
  have k : ∀ c R, (leafOcc r).content c = some R ↔ c = S.pick r.id r.nv ∧ R = [] := fun c R => by
    have : ∀ {n} (f : Fin n → S.Rec), n = 0 → List.ofFn f = [] := by rintro _ _ rfl; rfl
    rw [leafOcc, Occ.content, this _ (by split_ifs <;> rfl)]
    split_ifs with e <;> simp [e, eq_comm]
  exact ⟨⟨h, al, fun _ => ⟨(k _ _).2 ⟨rfl, rfl⟩, fun c R => (k c R).1⟩, fun c R e => ⟨((k c R).1 e).1 ▸ s, (absurd lf ·)⟩⟩,
    fun c ⟨j, l⟩ => absurd l (by dsimp only; split_ifs <;> exact Nat.not_lt_zero _)⟩
theorem Calls.lift_means {X : Calls S} {O O' : Type} (fin : X.Tab → O → O') {c} (p : Wp X.W X.A O) : ∀ tr tm n m n', p.Costs c n m → n ≤ n' →
    (X.lift fin p tr tm).Asks (fun q => ∃ g w, X.Means g w q.1) n' := by
  induction p with
  | done o => exact fun _ _ _ _ _ _ _ => trivial
  | coin n μ nx ih => exact fun _ _ _ _ _ h le i => ih i _ _ _ _ _ (h i) le
  | ask w nx ih =>
    intro tr tm n m n' h le
    rw [Calls.lift]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ (h.2.2 _) (by omega)
    | none =>
      simp only [Option.elim_none]
      split_ifs with x
      exacts [⟨⟨_, _, x.choose_spec.1⟩, h.1.trans_le le, fun _ _ => ih _ _ _ _ _ _ (h.2.2 _) (by omega)⟩, fun _ => ih _ _ _ _ _ _ (h.2.2 _) (by omega)]
theorem Run.flds_le (R : Run S) {k n} (h : R.p.Asks (fun q => #{x | S.Field x q.1} ≤ k) n) (s) : #(R.flds s) ≤ k * n := by
  obtain ⟨⟨a, H⟩, -⟩ := nonempty_of_sum_ne_zero ((Tree.fresh S.oracle R.t s).total.trans_ne one_ne_zero)
  have m := R.t.mem_log_graft s a H
  obtain ⟨c, d⟩ := (R.p.good R.fl _ (R.t.graft s a H)).2 _ _ h
  refine (card_le_card (t := (R.t.log (R.t.graft s a H)).toFinset.biUnion fun e => {x | S.Field x (R.t.qry e.1).1}) fun x y => ?_).trans
    ((card_biUnion_le_card_mul _ _ k fun e y => d _ (List.mem_map_of_mem (List.mem_toFinset.1 y))).trans ?_)
  · exact mem_biUnion.2 ((mem_filter.1 y).2.elim (fun z => ⟨_, List.mem_toFinset.2 m, mem_filter.2 ⟨mem_univ _, z⟩⟩)
      fun ⟨e, u, z⟩ => ⟨e, List.mem_toFinset.2 (R.t.past_sub _ _ m u), mem_filter.2 ⟨mem_univ _, z⟩⟩)
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans ((R.t.log_length _).trans c))
theorem Spec.two {Z : Spec S} (lf : ∀ id, S.leaf id) {g w q} (h : Z.Means g w q) : #{x | S.Field x q} ≤ 2 := by
  have k : ∀ {q} (a b : S.Link), (∀ x, S.Field x q → x = a ∨ x = b) → #{x | S.Field x q} ≤ 2 := fun a b e =>
    (card_le_card fun x m => by simpa using e x (mem_filter.1 m).2).trans (card_le_two (a := a) (b := b))
  cases h with
  | @l0 _ a => exact k a a fun _ f => absurd (lf _) f.1
  | @l1 _ _ _ a => exact k a a fun _ f => .inl f.symm
  | n0 n => exact absurd (lf _) n
  | n1 n => exact absurd (lf _) n
  | @one _ _ _ _ _ a => exact k a a fun _ f => .inl (List.mem_singleton.1 f)
  | @pair a c => exact k a c fun _ f => by simpa [Sys.Field] using f
  | @top _ a => exact k a a fun _ f => .inl (List.mem_singleton.1 f)
variable {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- **hQ and hT** of Flat.Hyp, for ANY program on the specified calls, with no node type. -/
theorem Told.budgets {G : Spec S} (X : Told is P G) (lf : ∀ id, S.leaf id) {ε} (Λ : Seals X.toReads G.A ε) (em) :
    let Γ := (X.bare.whole.reading Λ em).game; (∀ H, Γ.M.t.nq H ≤ X.Q) ∧ ∀ s, #(Γ.M.flds s) ≤ 2 * X.Q :=
  ⟨(X.bare.whole.reading Λ em).game.run.budget, (X.bare.whole.reading Λ em).game.run.flds_le
    ((Calls.lift_means _ _ _ _ _ _ _ (X.bare.whole.reading Λ em).costs le_rfl).mono fun _ ⟨_, _, m⟩ => Spec.two lf m)⟩
theorem Calls.out3 {X : Calls S} {O O1 O2 O3 : Type} (fin : X.Tab → O2 → O3) (g : X.Tab → O1 → O2) (f : X.Tab → O → O1) {A} (p : Wp X.W X.A O) :
    p.Outs A → ∀ t1 t2 tr tm tb L o', (X.lift fin ((p.track f t1).track g t2) tr tm).Runs tb L o' → ∃ a b c o, A o ∧ o' = fin a (g b (f c o)) := by
  induction p with
  | done o => exact fun u _ _ _ _ _ _ _ h => ⟨_, _, _, _, u, h.2⟩
  | coin n μ nx ih => exact fun u _ _ _ _ _ _ _ ⟨i, hh⟩ => ih i (u i) _ _ _ _ _ _ _ hh
  | ask w nx ih =>
    intro u t1 t2 tr tm tb L o'
    rw [Wp.track, Wp.track, Calls.lift]
    cases tr w with
    | some a => exact ih _ (u _) _ _ _ _ _ _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [fun ⟨_, _, _, ⟨_, hh⟩, _⟩ => ih _ (u _) _ _ _ _ _ _ _ hh, fun ⟨_, hh⟩ => ih _ (u _) _ _ _ _ _ _ _ hh]
/-- What the game outputs, for a program whose outputs lie in A. -/
theorem Bare.outs (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε) (em) {A} (h : X.p.Outs A) (H) : ∃ a b o, A o ∧
    (X.whole.reading Λ em).game.out H = X.vet a (Λ.v9 b (Λ.read b) (X.toReads.whole o)) := by
  obtain ⟨a, b, _, o, u, e⟩ := Calls.out3 _ _ _ X.p h _ _ _ _ _ _ _ (runs (X.whole.reading Λ em).game.fl (X.whole.reading Λ em).game.p _ H)
  exact ⟨a, b ∘ em, o, u, e⟩
end LoggedLedger
#print axioms LoggedLedger.Spec.leaf_reach
#print axioms LoggedLedger.Told.budgets
