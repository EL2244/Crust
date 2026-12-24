import Join.RaidLift
import Join.SealTop
/-! Theft and freezing on the specified calls: the device calls G for ty, for the digests of its header and for its rounds;
the verifier's tests and the seal test are run on the real table. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog Prover
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] (G : Spec S) (P : Prover S) {O O' Out β : Type}
namespace Spec
/-- The calls for a constant, inner ones first. -/
def ev : Tm G.Lb → (S.Link → Wp G.W G.A β) → Wp G.W G.A β
  | .c0 l, k => .ask (.con l []) fun a => k (G.lk a)
  | .c1 l t, k => ev t fun x => .ask (.con l [x]) fun a => k (G.lk a)
  | .c2 l t u, k => ev t fun x => ev u fun y => .ask (.con l [x, y]) fun a => k (G.lk a)
noncomputable def chk (k : S.Link) : List (Nm S × S.Link) → Wp G.W G.A (Option S.Link)
  | [] => .done (some k)
  | z :: l => .ask (.dg z.1) fun a => if G.lk a = z.2 then chk k l else .done none
/-- Before its rounds the device gets ty and tests the digests of its header; it refuses (none) if one is false. -/
noncomputable def ready (e : P.Req) : Wp G.W G.A (Option S.Link) :=
  G.ev (G.ty P.id) fun k => if G.full (P.x e) then G.chk k (G.need (P.x e)) else .done none
def round (k : S.Link) (i : ℕ) (prev : S.Hd ⊕ S.Link) (τ : S.T) : G.W := .leaf k i (prev.map G.sh id) (S.D P.id i τ) (P.cl τ)
variable {G P}
theorem ev_ens {E} (t : Tm G.Lb) : ∀ (k : _ → Wp G.W G.A β) tr, (∀ x tr', (∀ u y, G.calls.gr tr u y → G.calls.gr tr' u y) →
    G.Ev (G.calls.gr tr') t x → (k x).Ens E tr') → (G.ev t k).Ens E tr := by
  have up : ∀ {g g' t x}, (∀ u y, g u y → g' u y) → G.Ev g t x → G.Ev g' t x := fun h e =>
    e.reach (s := fun _ => True) (fun _ _ y _ => ⟨h _ _ y, fun _ _ => trivial⟩) trivial
  have m := fun {tr w a} h u k => Calls.means_up (X := G.calls) (tr := tr) (w := w) (a := a) h (u := u) (k := k)
  induction t with
  | c0 => exact fun _ _ h a u => h _ _ (m u) (.c0 ⟨a, Function.update_self _ _ _, rfl⟩)
  | c1 _ _ i => exact fun _ _ h => i _ _ fun _ _ s e a u => h _ _ (fun _ _ y => m u _ _ (s _ _ y)) (.c1 (up (m u) e) ⟨a, Function.update_self _ _ _, rfl⟩)
  | c2 _ _ _ i j =>
    exact fun _ _ h => i _ _ fun _ _ s e => j _ _ fun _ _ s' e' a u => h _ _ (fun _ _ y => m u _ _ (s' _ _ (s _ _ y)))
      (.c2 (up (m u) (up s' e)) (up (m u) e') ⟨a, Function.update_self _ _ _, rfl⟩)
theorem ready_ens (e : P.Req) (tr) : (G.ready P e).Ens (fun tr t => ∀ k ∈ t, G.Ev (G.calls.gr tr) (G.ty P.id) k ∧ G.Tru (G.calls.gr tr) (P.x e)) tr := by
  refine ev_ens _ _ _ fun k tr _ v => ?_
  split_ifs with f
  swap; · exact nofun
  have : ∀ l tr, G.Ev (G.calls.gr tr) (G.ty P.id) k → (∀ z ∈ G.need (P.x e), z ∈ l ∨ G.calls.gr tr (.dg z.1) z.2) → (G.chk k l).Ens
      (fun tr t => ∀ k ∈ t, G.Ev (G.calls.gr tr) (G.ty P.id) k ∧ G.Tru (G.calls.gr tr) (P.x e)) tr := fun l => by
    induction l with
    | nil => rintro tr v h _ ⟨⟩; exact ⟨v, f, fun z m => (h z m).resolve_left nofun⟩
    | cons y l ih =>
      intro tr v h a u
      dsimp only
      split_ifs with c
      swap; · exact nofun
      exact ih _ (v.reach (s := fun _ => True) (fun _ _ y _ => ⟨Calls.means_up (X := G.calls) u y, fun _ _ => trivial⟩) trivial) fun z m =>
        (h z m).elim (fun x => (List.mem_cons.mp x).elim (fun x => .inr ⟨a, x ▸ Function.update_self _ _ _, x ▸ c⟩) .inl)
          fun x => .inr (Calls.means_up (X := G.calls) u x)
  exact this _ _ v fun _ => .inl
def _root_.LoggedLedger.Tm.size {L : Type} : Tm L → ℕ
  | .c0 _ => 1
  | .c1 _ a => a.size + 1
  | .c2 _ a b => a.size + b.size + 1
/-- What a press costs before its rounds: the calls of ty (a field for each but the last), the digests of the header. -/
theorem ready_costs (e : P.Req) : (G.ready P e).Costs (fun w => (G.flds w).length) ((G.need (P.x e)).length + (G.ty P.id).size)
    (((G.need (P.x e)).map (·.1.length)).sum + ((G.ty P.id).size - 1)) := by
  have p : ∀ t : Tm G.Lb, 0 < t.size := fun t => by cases t <;> exact Nat.succ_pos _
  have a : ∀ (t : Tm G.Lb) (k : _ → Wp G.W G.A (Option S.Link)) n m n' m', (∀ x, (k x).Costs (fun w => (G.flds w).length) n m) →
      n' = n + t.size → m' = m + (t.size - 1) → (G.ev t k).Costs (fun w => (G.flds w).length) n' m' := fun t => by
    induction t with
    | c0 => rintro k n m _ _ h rfl rfl; exact ⟨n.succ_pos, Nat.zero_le _, fun _ => h _⟩
    | c1 _ t i =>
      exact fun k n m _ _ h x y => i _ (n + 1) (m + 1) _ _ (fun _ => ⟨n.succ_pos, Nat.le_add_left 1 m, fun _ => h _⟩)
        (by rw [x, Tm.size]; omega) (by have := p t; rw [y, Tm.size]; omega)
    | c2 _ t u i j =>
      exact fun k n m _ _ h x y => i _ _ _ _ _ (fun _ => j _ (n + 1) (m + 2) _ _ (fun _ => ⟨n.succ_pos, Nat.le_add_left 2 m, fun _ => h _⟩) rfl rfl)
        (by rw [x, Tm.size]; omega) (by have := p t; have := p u; rw [y, Tm.size]; omega)
  refine a _ _ _ _ _ _ (fun k => ?_) rfl rfl
  split_ifs
  swap; · trivial
  induction G.need (P.x e) with
  | nil => trivial
  | cons z l ih =>
    refine ⟨Nat.succ_pos _, by simp [flds], fun a => ?_⟩
    dsimp only
    split_ifs
    exacts [by simpa [flds] using ih, trivial]
end Spec
variable (O) in
/-- All parties but the devices, on calls. -/
inductive Pw where
  | done (o : O)
  | coin (n : ℕ) (ν : Law (Fin n)) (nx : Fin n → Pw)
  | ask (w : G.W) (nx : G.A → Pw)
  | press (e : P.Req) (nx : Option P.Resp → Pw)
namespace Pw
variable {G P}
/-- The real run: Prover.real with every query a specified call. -/
noncomputable def real (fin : Option O → List (P.Req × S.Root) → Out) (coins : P.Req → Law P.Rc) :
    Pw G P O → List (P.Req × S.Root) → Wp G.W G.A Out
  | done o, hs => .done (fin (some o) hs)
  | coin n ν nx, hs => .coin n ν fun i => (nx i).real fin coins hs
  | ask w nx, hs => .ask w fun a => (nx a).real fin coins hs
  | press e nx, hs => (G.ready P e).bind fun t => t.elim ((nx none).real fin coins hs) fun k =>
      .draw (coins e) fun r => .draw P.kl fun κ => .draw (Law.pi fun _ : P.Pos => P.sl) fun s =>
      let lv := fun p : P.Pos => S.h (P.col (s p) (P.f r p))
      G.calls.rounds P (G.round P k) (fin none ((e, P.root e κ lv) :: hs)) (P.msg r)
        (fun τ c => (nx (some (τ, lv, fun p => (P.cols r c p).map (·, s p)))).real fin coins ((e, P.root e κ lv) :: hs))
        (S.last P.id + 1) (.inl (P.x e)) (.first (P.y e) (P.root e κ lv)) []
/-- The same parties in World's game; g is their last step, on the copy of the table. -/
noncomputable def flat (g : G.calls.Tab → O → O') : Pw G P O → G.calls.Tab → Calls.Tm S → P.Adv Unit O'
  | done o, tr, _ => .done (g tr o)
  | coin n ν nx, tr, tm => .coin n ν fun i => (nx i).flat g tr tm
  | ask w nx, tr, tm => G.calls.via (fun a => (nx a).flat g) (.ask w .done) tr tm
  | press e nx, tr, tm => G.calls.via (fun t tr tm => t.elim ((nx none).flat g tr tm) fun k => .press e fun r =>
      G.calls.via (fun _ => (nx (some r)).flat g) (G.calls.redo P (G.round P k) r.1 (S.last P.id + 1) 0 (.inl (P.x e))) tr tm)
      (G.ready P e) tr tm
/-- At most n calls with m fields; a press counts its calls, the rounds twice. -/
def Costs : Pw G P O → ℕ → ℕ → Prop
  | done _, _, _ => True
  | coin _ _ nx, n, m => ∀ i, (nx i).Costs n m
  | ask w nx, n, m => 0 < n ∧ (G.flds w).length ≤ m ∧ ∀ a, (nx a).Costs (n - 1) (m - (G.flds w).length)
  | press e nx, n, m => ∃ n0 m0 n' m', (G.ready P e).Costs (fun w => (G.flds w).length) n0 m0 ∧ n0 + 2 * (S.last P.id + 1) + n' ≤ n ∧
      m0 + (S.last P.id + 1) * ((G.roots (G.sh (P.x e))).length + 1) + m' ≤ m ∧ ∀ r, (nx r).Costs n' m'
variable {g : G.calls.Tab → O → O'}
theorem asks (a : Pw G P O) : ∀ tr tm n m, a.Costs n m → (a.flat g tr tm).Asks n := by
  induction a with
  | done => exact fun _ _ _ _ _ => trivial
  | coin _ _ _ ih => exact fun _ _ _ _ h i => ih i _ _ _ _ (h i)
  | ask _ _ ih =>
    exact fun _ _ _ _ h => Calls.via_asks (κ := fun _ => 0) (fun a _ _ => ih a _ _ _ _ (h.2.2 a)) _ _ _ 1 0 _ ⟨one_pos, le_rfl, fun _ => trivial⟩
      (by have := h.1; omega)
  | press e _ ih =>
    rintro _ _ _ _ ⟨n0, _, n', _, x, le, -, h⟩
    refine Calls.via_asks (z := 2 * (S.last P.id + 1) + n') ?_ _ _ _ _ _ _ x (by omega)
    rintro (_ | k) _ _
    exacts [Calls.adv_mono _ (by omega) (ih _ _ _ _ _ (h _)), ⟨by omega, fun r => Calls.via_asks (fun _ _ _ => ih _ _ _ _ _ (h _)) _ _ _ _ _ _
      (Calls.redo_costs _ _ _ _) (by omega)⟩]
theorem lazy {Pos Col Str : Type} [Inhabited Col] {U : Wires G.A Pos Col Str} {em D} (b : G.calls.Beside U em)
    (d : ∀ tr o, D (tr ∘ em) (g tr o)) (a : Pw G P O) : ∀ tr tm n m, a.Costs n m → (a.flat g tr tm).Lazy U D (tr ∘ em) n := by
  induction a with
  | done => exact fun _ _ _ _ _ => .done (d _ _)
  | coin _ _ _ ih => exact fun _ _ _ _ h => .coin fun i => ih i _ _ _ _ (h i)
  | ask _ _ ih =>
    exact fun _ _ _ _ h => b.via (κ := fun _ => 0) (fun a _ _ => ih a _ _ _ _ (h.2.2 a)) _ _ _ 1 0 _ ⟨one_pos, le_rfl, fun _ => trivial⟩
      (by have := h.1; omega)
  | press e _ ih =>
    rintro _ _ _ _ ⟨n0, _, n', _, x, le, -, h⟩
    refine b.via (z := 2 * (S.last P.id + 1) + n') ?_ _ _ _ _ _ _ x (by omega)
    rintro (_ | k) _ _
    exacts [Calls.lazy_mono (X := G.calls) (ih _ _ _ _ _ (h _)) (Nat.le_add_left _ _), .press (by omega) fun r => b.via (fun _ _ _ => ih _ _ _ _ _ (h _)) _ _ _ _ _ _
      (Calls.redo_costs _ _ _ _) le_rfl]
/-- The real run against World's: n calls, c links ever seen. -/
theorem lifted {g : G.calls.Tab → O → O} {fin : Option O → _ → Out} {coins} {k : G.calls.Tab → Out → ℝ} {kk : Calls.Tm S → Out → ℝ}
    (k1 : ∀ tr o, k tr o ≤ 1) (k0 : ∀ tm o, 0 ≤ kk tm o) (st : ∀ tr tm hs, k tr (fin none hs) ≤ kk tm (fin none hs))
    (hk : ∀ tr tm o hs, (∀ q x, G.calls.Sees tr q x → tm q = some (none, x)) → k tr (fin (some o) hs) ≤ kk tm (fin (some (g tr o)) hs))
    (c : ℕ) (a : Pw G P O) : ∀ hs tr tm seen n m, G.calls.Inv seen tr tm → a.Costs n m → seen.length + m + n ≤ c →
    (a.real fin coins hs).val G.calls.μ k tr ≤ Prog.val S.oracle (Calls.fl S) kk ((a.flat g tr tm).run fin (P.real coins false) hs) tm +
      n * (c / Fintype.card S.Link) := by
  have ea : ∀ {α : Type} [Fintype α] (ν : Law α) {f f' : α → ℝ} {b : ℝ}, (∀ i, f i ≤ f' i + b) → ν.E f ≤ ν.E f' + b := fun ν _ _ _ h =>
    (ν.E_mono h).trans_eq ((ν.E_add _ _).trans (congrArg _ (ν.E_const _)))
  have up : ∀ {x y : ℝ} (i j : ℕ) {n : ℕ}, i + j ≤ n → x ≤ y + (i * (c / Fintype.card S.Link) + j * (c / Fintype.card S.Link)) →
      x ≤ y + n * (c / Fintype.card S.Link) := fun _ _ _ le h => h.trans (by rw [← add_mul, ← Nat.cast_add]; gcongr)
  induction a with
  | done o =>
    exact fun _ tr tm _ n _ h _ _ => (hk tr tm o _ fun q x ⟨_, _, m, e, r⟩ => by rw [h.agree _ _ _ e m, r]; rfl).trans
      (le_add_of_nonneg_right (by positivity))
  | coin n ν nx ih => exact fun _ _ _ _ _ _ h x le => ea ν fun i => ih i _ _ _ _ _ _ h (x i) le
  | ask w nx ih =>
    intro hs tr tm seen n m h ⟨n0, cm, x⟩ le
    exact up (n - 1) 1 (by omega) (Calls.via_le k0 k1 (z := m - (G.flds w).length + (n - 1)) (E := fun _ _ => True) (by positivity)
      (fun a _ _ _ i _ l => ih a hs _ _ _ _ _ i (x a) (by omega)) (.ask w .done) _ _ _ 1 _ h (fun _ _ => trivial)
      ⟨one_pos, le_rfl, fun _ => trivial⟩ (by show _ + (G.flds w).length + _ + _ ≤ _; omega))
  | press e nx ih =>
    rintro hs tr tm seen n m h ⟨n0, m0, n', m', x, ln, lm, y⟩ le
    refine up (n' + (S.last P.id + 1)) n0 (by omega) ?_
    rw [real, flat]
    refine Calls.via_le k0 k1 (z := (S.last P.id + 1) * ((G.roots (G.sh (P.x e))).length + 1 + 1) + (m' + n')) (by positivity) ?_ _ _ _ _ _ _ h
      (Spec.ready_ens e tr) x (by rw [Nat.mul_succ]; omega)
    rintro (_ | t) tr tm seen h v le <;> refine up n' (S.last P.id + 1) le_rfl ?_
    · exact (ih _ _ _ _ _ _ _ h (y _) (by omega)).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
    refine ea _ fun _ => ea _ fun _ => ea _ fun _ => ?_
    refine Calls.rounds_le k0 k1 (z := m' + n') (φ := (G.roots (G.sh (P.x e))).length + 1) (by positivity) (st · · _)
      (fun _ _ _ _ _ i l => ih _ _ _ _ _ _ _ i (y _) (by omega)) _ _ (.first _ _) [] _ _ _ h (fun _ => rfl) ?_ (by omega)
    rintro i (hd | l) τ lt u
    · obtain ⟨e1, rfl⟩ := u.resolve_right nofun
      obtain rfl := Sum.inl.inj e1
      exact ⟨le_rfl, .l0 P.leaf (v t rfl).1 (v t rfl).2 rfl⟩
    · exact ⟨Nat.le_add_left 1 _, .l1 P.leaf (v t rfl).1 (by simp at lt; omega)⟩
end Pw
end
end LoggedLedger
