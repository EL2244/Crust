import Vrf.Ring.Quantum.Proof.SoundRare
import Vrf.Vole.Sound.Proof.Flat
/-! # What the verifier's run reads -/
noncomputable section
namespace Vrf.Ring.Setup
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk.Digests
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M A B : Type}

section Any
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {f : (x : Q) → Prog Q' R' (R x)} {G U : Table R'} {p : Prog Q R α}
theorem seen_via (h : Vole.Seen G U (p.via f)) : Vole.Seen (fun x => val G (f x)) (fun x => val U (f x)) p := by
  induction p with
  | ret a => exact seen_pure a
  | draw p k ih => exact ih _ h
  | ask z k ih => obtain ⟨a, b⟩ := seen_bind.1 h; exact seen_ask.2 ⟨a.val, ih _ b⟩
theorem seen_each {n} {c : Fin n → Prog Q' R' α} (h : Vole.Seen G U (each n c)) (j) : Vole.Seen G U (c j) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    obtain ⟨a, b⟩ := seen_bind.1 h
    cases j using Fin.cases with
    | zero => exact a
    | succ j => exact ih (c := fun i => c i.succ) (seen_bind.1 b).1 j
variable {S : Shape} {L : Rel S.K S.Wit S.Pad} (O : Ops L Q R) (x : L.St × Proof O)
/-- The steps of a run that opens the tree. -/
theorem opened {y} (e : val (fun x => val G (f x)) (O.recover (O.saltOf (fun x => val G (f x)) x) x.2) = some y)
    (h : Vole.Seen G U ((O.verify x.1 x.2).via f)) : let σ := O.saltOf (fun x => val G (f x)) x
    Vole.Seen G U ((O.salt x.1 x.2.sent).via f) ∧ Vole.Seen G U ((O.recover σ x.2).via f) ∧
    Vole.Seen G U ((O.C.first x.1 σ y.1 x.2.later.m0).via f) ∧ Vole.Seen G U ((O.C.accepts x.1 σ y.1 y.2 x.2.later).via f) := by
  unfold Ops.saltOf at e ⊢
  simp only [Ops.verify, via_bind, seen_bind, val_via, e] at h
  refine ⟨h.1, h.2.1, ?_, h.2.2⟩
  have := h.2.2
  simp only [Chain.accepts, Chain.replay, via_bind, seen_bind] at this
  exact this.1.1
/-- The values of a run. -/
structure Parts where
  (σ : O.Salt) (f : S.First) (h₁ : O.C.D) (β : Fin S.ln → S.K) (h₂ : O.C.D) (a₀ : S.K) (seeds : S.Leaves S.Seed) (m : L.Mat)
  (χ : L.NH → S.K) (h₃ : O.C.D)
def parts (g : Table R) : Parts O :=
  let σ := O.saltOf g x; let f := (O.firstOf g x).1; let q := (O.firstOf g x).2; let π := x.2.later
  ⟨σ, f, O.C.h₁ g x.1 σ f π, O.C.β g x.1 σ f q π, (O.C.stage g x.1 σ f q π 0).1, O.C.a₀ g x.1 σ f q π,
    (val g (O.T.regrow σ π.c x.2.opening)).getD fun _ _ => default, (O.C.c₁ g x.1 σ f π).1, O.C.χ g x.1 σ f q π, O.C.h₃ g x.1 σ f q π⟩
theorem parts_seen {y} (e : val (fun x => val G (f x)) (O.recover (O.saltOf (fun x => val G (f x)) x) x.2) = some y)
    (h : Vole.Seen G U ((O.verify x.1 x.2).via f)) : parts O x (fun x => val U (f x)) = parts O x (fun x => val G (f x)) ∧
    (parts O x fun x => val G (f x)).f = y.1 := by
  obtain ⟨a, b, -, d⟩ := opened O x e h
  have eσ : O.saltOf (fun x => val U (f x)) x = O.saltOf (fun x => val G (f x)) x := (seen_via a).val
  have ef : O.firstOf (fun x => val U (f x)) x = y ∧ O.firstOf (fun x => val G (f x)) x = y := by
    unfold Ops.firstOf; rw [eσ, (seen_via b).val, e]; exact ⟨rfl, rfl⟩
  have w := Chain.saw (seen_via d)
  have r := (seen_bind.1 (seen_via b)).1.val
  simp only [parts, eσ, ef.1, ef.2, w.h₁, w.β, w.stage, w.a₀, w.c₁, w.h₃, r, Chain.χ, w.chi.val, and_true]
theorem parts_lucky {g : Table R} {ε} (D : L.Doom ε) (inj : Injective S.lift) (gr : L.Graded (S.dm + 1)) (z : L.more = 0)
    (a : val g (O.verify x.1 x.2) = true) (no : D.False x.1 x.2.later.m0 x.2.later.m1) : let p := parts O x g; let π := x.2.later
    let P := Set.range fun c => (c, tagsOf O g p.σ p.f c (chosen O g p.σ p.f)); let A := L.passLine x.1 π.m0 P p.m π.α p.β
    let l := (O.C.stage g x.1 p.σ p.f (O.firstOf g x).2 π L.more).2
    val g (O.C.last p.h₃ π.ctr) = some π.c ∧
    ((∃ i j s, s ≠ p.seeds i j ∧ Count.com O g p.σ i j s = p.f.1 i j ∧ Count.com O g p.σ i j (p.seeds i j) = p.f.1 i j) ∨
    L.LuckyLine x.1 π.m0 P p.m ∨ L.LuckyChi x.1 π.m0 A l p.χ ∨ LuckyLast A (L.batch x.1 π.m0 l p.χ) π.a p.a₀ π.c) := by
  intro p π P A l
  obtain ⟨a1, a2, -⟩ := O.accepted g x a
  have v := (Chain.val_accepts ..).1 a2
  refine ⟨v.2, ?_⟩
  rcases onePoint _ _ _ _ O g _ x.2 (O.firstOf g x).1 (O.firstOf g x).2 a1 with ⟨s, hs, i, j, hj, s', ne, eq⟩ | k
  · obtain ⟨s₀, e₀, hc, -⟩ := recover_some O g _ (F := (O.firstOf g x).1) (q := (O.firstOf g x).2) a1
    obtain rfl := Option.some.inj (hs.symm.trans e₀)
    have : p.seeds = s := congrArg (Option.getD · _) hs
    rw [this]
    exact .inl ⟨i, j, s', ne, eq.trans (hc i j hj), hc i j hj⟩
  · rcases (unlucky S L _ _ _ _ O.C g x.1 p.σ p.f (O.firstOf g x).2 π ε D P inj gr ⟨π.c, congrArg _ k.symm⟩ v.1).2.2 no with
      l | ⟨_, y, -⟩ | l
    exacts [.inr (.inl l), absurd (z ▸ y) (Nat.not_lt_zero _), .inr (.inr l)]
end Any

variable (S X M) in
/-- What the run reads. -/
structure Trace where
  (x : S.Ctx X M) (seeds : S.G.Leaves S.Seed) (m : Rel.Mat (S := (S.whole X M).S) (S.whole X M).R) (χ : (S.whole X M).R.NH → S.G.K) (h₃ : S.z.D) (ctr : Fin S.z.counters)
variable (T : Table (S.digests ℓ X M).Ans) (y : S.St X M × Proof (S.whole X M).ops)
def trace : S.Trace X M :=
  let p := parts (S := (S.whole X M).S) (S.whole X M).ops y (model T); let π := y.2.later
  ⟨⟨y.1.1, y.2.sent, T (.inner (.inl y.1.1.root)), p.σ, p.f, fun j => T (.inner (.inr (j, p.σ, ℓ.lane j p.f.1))), p.h₁, π.α,
    p.β, p.h₂, π.a, p.a₀⟩, p.seeds, p.m, p.χ, p.h₃, π.ctr⟩
def saltMark (s : S.St X M) (r : S.z.Sent) : (S.digests ℓ X M).Mark := ⟨.inl (s.1.x, s.1.m, s.1.v, r), s.1.root, s.2⟩
def firstMark (σ : S.z.Salt) (f : (S.whole X M).S.First) : (S.digests ℓ X M).Mark := ⟨.inr (σ, f.2), f.1⟩
theorem run_salt (s r) : ((S.whole X M).ops.salt s r).via (S.digests ℓ X M).run = (S.digests ℓ X M).twice (saltMark s r) :=
  (bind_ret _).trans ((run_e (saltMark s r)).trans (id_map _))
theorem run_first (h : S.z.binds = false) (s σ f) :
    ((S.whole X M).ops.C.first s σ f ()).via (S.digests ℓ X M).run = (S.digests ℓ X M).twice (firstMark σ f) := by
  have : (S.whole X M).ops.C.first s σ f () = at' (.first none σ f ()) := by
    show at' (X := (S.whole X M).X) (.first (if S.z.binds then some s else none) σ f ()) = _
    rw [h]; rfl
  rw [this]
  exact (bind_ret _).trans ((run_e (firstMark σ f)).trans (id_map _))
theorem val_twice (τ) : val T ((S.digests ℓ X M).twice τ) = T (.outer τ.1 fun j => T (.inner ((S.digests ℓ X M).parts τ.1 τ.2 j))) := by
  rw [twice, val_bind]; erw [val_each]; rfl
theorem trace_chained (h : S.z.binds = false) : let r := trace T y
    r.x.Chained T r.h₃ ∧ r.m = (T (Hash.one r.x.h₁)).1 ∧ r.χ = T (Hash.chi r.x.h₂) :=
  ⟨⟨rfl, ((val_via ..).symm.trans ((congrArg (val T) (run_salt ..)).trans (val_twice ..))).symm, fun _ => rfl,
    ((val_via ..).symm.trans ((congrArg (val T) (run_first h ..)).trans (val_twice ..))).symm,
    (model_rest T ⟨.second .., _⟩).symm, (model_rest T ⟨.third .., _⟩).symm⟩,
    congrArg Prod.fst (model_rest T ⟨.one _, _⟩), model_rest T ⟨.chi _, _⟩⟩
/-- The opening gives a first message. -/
def Opens : Prop := ∃ v, val (model T) ((S.whole X M).ops.recover ((S.whole X M).ops.saltOf (model T) y) y.2) = some v
/-- The verifier on the code's hashes. -/
def check : Prog (S.Hash ℓ X M) (S.digests ℓ X M).Ans Bool := ((S.whole X M).ops.verify y.1 y.2).via (S.digests ℓ X M).run
variable {T y}
theorem opens_of (a : val T (check y) = true) : Opens T y := ⟨_, (Ops.accepted (S := (S.whole X M).S) (model T) (S.whole X M).ops y ((val_via ..).symm.trans a)).1⟩
theorem trace_seen (h : S.z.binds = false) (o : Opens T y) {U} (s : Vole.Seen T U (check y)) : trace U y = trace T y := by
  obtain ⟨v, e⟩ := o
  obtain ⟨a, -, c, -⟩ := opened (S := (S.whole X M).S) (S.whole X M).ops y e s
  obtain ⟨p, f⟩ := parts_seen (S := (S.whole X M).S) (S.whole X M).ops y e s
  replace a := (congrArg (Vole.Seen T U) (run_salt ..)).mp a
  replace c := (congrArg (Vole.Seen T U) (run_first h ..)).mp c
  have ρ : U (.inner (.inl y.1.1.root)) = T (.inner (.inl y.1.1.root)) := seen_call.1 (seen_each (seen_bind.1 a).1 ⟨0, Nat.one_pos⟩)
  have l (j) := seen_call.1 (seen_each (seen_bind.1 c).1 j)
  rw [← f] at l
  unfold trace model
  rw [p, ρ]
  exact congrArg (fun d => Trace.mk ⟨_, _, _, _, _, d, _, _, _, _, _, _⟩ _ _ _ _ _) (funext l)
theorem dooms (hβ : LinearIndependent (ZMod 2) S.β) : (S.outer X M).Dooms (S.doom X M) := fun s n m a _ c x => by
  by_contra f
  have f' := f
  simp only [Rel.Doom.Fails, doom, not_or, not_exists, not_not] at f'
  choose w hw using fun i => exists_bit (S.boolean X M _ _ [] x f'.1 f'.2 i)
  have e : Vole.up w (fun p => x (.inr p)) = x := funext fun | .inl i => hw i | .inr _ => rfl
  obtain ⟨w', -, k⟩ := S.reads X M hβ s m c a (fun _ => ()) w _ trivial (e ▸ f)
  exact n ⟨w', k⟩
/-- An opened commitment has a second seed. -/
def Trace.Twin (T : Table (S.digests ℓ X M).Ans) (r : S.Trace X M) : Prop := ∃ i j s, s ≠ r.seeds i j ∧ (T (Hash.leaf r.x.σ i j s)).1 = r.x.f.1 i j ∧
  (T (Hash.leaf r.x.σ i j (r.seeds i j))).1 = r.x.f.1 i j
theorem trace_lucky (h : S.Sized) {pts} (e : y.1.2 = pts y.1.1) (a : val T (check y) = true) (no : ¬ ∃ w, (S.outer X M).rel y.1 w) :
    let r := trace T y; let P := points T r.x.σ r.x.f
    r.Twin T ∨ r.x.Line pts P r.m ∨ r.x.Chi pts P r.m r.χ ∨
      (T (Hash.grind r.h₃ r.ctr)).val < S.z.num ∧ r.x.Last pts P r.m r.χ (T (Hash.delta r.h₃ r.ctr)) := by
  intro r P
  obtain ⟨v, l⟩ := parts_lucky (S := (S.whole X M).S) (S.whole X M).ops y (S.doom X M) h.exact.inj (S.graded X M) rfl ((val_via ..).symm.trans a)
    (dooms h.basis _ no _ _ trivial)
  have cm (σ i j s) : Count.com (S.whole X M).ops (model T) σ i j s = (T (Hash.leaf σ i j s)).1 := congrArg Prod.fst (model_rest T ⟨.leaf σ i j s, _⟩)
  have st : r.x.st pts = y.1 := Prod.ext rfl e.symm
  have v' : (T (Hash.grind r.h₃ r.ctr)).val < S.z.num ∧ T (Hash.delta r.h₃ r.ctr) = y.2.later.c := by
    rw [← show model T (Pt.grind r.h₃ r.ctr) = T (Hash.grind r.h₃ r.ctr) from model_rest T ⟨.grind .., _⟩,
      ← show model T (Pt.delta r.h₃ r.ctr) = T (Hash.delta r.h₃ r.ctr) from model_rest T ⟨.delta .., _⟩]
    change val _ (lastCall (X := (S.whole X M).X) r.h₃ r.ctr) = _ at v
    rw [lastCall, val_bind, val_ite] at v
    split_ifs at v with k
    · exact ⟨k, Option.some.inj v⟩
    · cases v
  simp only [Ctx.Line, Ctx.Chi, Ctx.Last, Ctx.passed, st, v'.2]
  exact l.imp (fun ⟨i, j, s, a, b, c⟩ => ⟨i, j, s, a, (cm ..).symm.trans b, (cm ..).symm.trans c⟩)
    (.imp_right (.imp_right fun l => ⟨v'.1, l⟩))

variable {u : S.Outputs ℓ X M} [Fintype B] [Nonempty B] {key : A → S.z.D} (Y : Way (B := B) u key)
  (pts : Stm (Fin S.N → Block) X M Block → Block × Block)
/-- The last call that is named. -/
def Way.pick (P : Set (Vole.Point (S.whole X M).S)) (r : S.Trace X M) : (S.Hash ℓ X M) ⊕ A := if r.x.Line pts P r.m then Y.one r.x.h₁ else if r.x.Chi pts P r.m r.χ then
  if Y.chi r.x.h₂ = Y.one r.x.h₁ then .inl (Hash.second r.x.h₁ r.x.α r.x.β) else Y.chi r.x.h₂ else .inl (Hash.grind r.h₃ r.ctr)
theorem Way.inp_one (h) : inp key (Y.one h) = h := by rcases Y.one_at h with e | ⟨_, a, e⟩ <;> rw [e]; exacts [rfl, a]
theorem Way.inp_chi (h) : inp key (Y.chi h) = h := by rcases Y.chi_at h with e | ⟨_, a, e⟩ <;> rw [e]; exacts [rfl, a]
/-- The chain a serves the matrix and the chain b the later calls. -/
structure Way.Staged (a b : (S.Hash ℓ X M) ⊕ A → ℕ) : Prop where
  (one : ∀ h, a (Y.one h) = 11) (chi : ∀ h, b (Y.chi h) = 12) (grind : ∀ h i, b (.inl (Hash.grind h i)) = 13)
  (second : ∀ h α β, b (.inl (Hash.second h α β)) = 0)
variable {Y pts}
theorem Way.pick_hit (h : S.Sized) (e) {a b} (z : Y.Staged a b) {g y} (p : y.1.2 = pts y.1.1) (acc : val (Y.tab g) (check y) = true)
    (no : ¬ ∃ w, (S.outer X M).rel y.1 w) : let r := trace (Y.tab g) y; let P := points (Y.tab g) r.x.σ r.x.f
    r.Twin (Y.tab g) ∨ (Y.links e pts (if r.x.Line pts P r.m then a else b)).Hit g (fun j => .inl (r.x.point ℓ j)) (Y.pick pts P r) := by
  intro r P
  obtain ⟨c, em, eχ⟩ := trace_chained (Y.tab g) y h.loose
  refine (trace_lucky h p acc no).imp_right fun l => ?_
  change r.x.Line pts P r.m ∨ r.x.Chi pts P r.m r.χ ∨ _ at l
  unfold Way.pick
  split_ifs with w₁ w₂ w₃
  · refine Way.hit e c (.inl ⟨z.one _, by rw [Y.inp_one], ?_⟩) (fun _ => Y.inp_one _) (by simp [z.one]) (by simp [z.one])
    rw [Y.inp_one, ← em]; exact w₁
  · refine Way.hit e c (.inr (.inr (.inr ⟨z.second .., _, _, rfl, c.second.trans ?_⟩))) (by simp [z.second]) (by simp [z.second])
      (by simp [z.second])
    exact (Y.inp_chi _).symm.trans ((congrArg _ w₃).trans (Y.inp_one _))
  · refine Way.hit e c (.inr (.inl ⟨z.chi _, by rw [Y.inp_chi], w₃, ?_⟩)) (by simp [z.chi]) (fun _ => Y.inp_chi _) (by simp [z.chi])
    rw [Y.inp_chi, ← em, ← eχ]; exact w₂
  · obtain ⟨l₁, l₂⟩ := (l.resolve_left w₁).resolve_left w₂
    refine Way.hit e c (.inr (.inr (.inl ⟨z.grind .., _, rfl, l₁, ?_⟩))) (by simp [z.grind]) (by simp [z.grind]) fun _ => rfl
    rw [← em, ← eχ]; exact l₂
end Vrf.Ring.Setup
