import Join.FormatGrid
/-! A slot's table in its families of tests, and what it means on the symbols of calls. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds
variable {B K Gk Gm Rc Bd Ca Ca' Sc : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Gm] [Fintype Ca] [Fintype Ca'] [Fintype Sc] (ga : Gm → (Gk → K) → K)
/-- The sponge on whole blocks of 68 symbols; strings hold their own padding. -/
abbrev blocks (p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)) : Sponge B K (Fin 4) :=
  ⟨68, 32, p, fun _ => [], fun n => (n - 1) / 68, fun n => by omega, Fin.castLE (by norm_num)⟩
abbrev Sy (Ca : Type) := Ca × Bool × Fin 68
/-- Tests on symbols V: conditions Sc, two forms on bits, one vector. -/
structure Tests (B K Gk Gm Rc V Sc : Type) [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] where
  a : Rc → Sc → Af B K V
  γ : Rc → Fin 2 → (V → B) →ₗ[F2] K
  va : Rc → Gk → Af B K V
  g : Rc → Sc → Gm → K
def Tests.Hold {V : Type} (t : Tests B K Gk Gm Rc V Sc) (ub : Sc → Fin 2 → K) (r : Rc) (s : V → B) : Prop :=
  ∀ e, (t.a r e).ev s + ∑ φ, ub e φ * t.γ r φ s + ∑ j, t.g r e j * ga j (fun n => (t.va r n).ev s) = 0
def Tests.at {V V' : Type} (t : Tests B K Gk Gm Rc V Sc) (ι : Rc → V → V') : Tests B K Gk Gm Rc V' Sc :=
  ⟨fun r e => ((t.a r e).1 ∘ₗ LinearMap.funLeft B B (ι r), (t.a r e).2), fun r φ => t.γ r φ ∘ₗ LinearMap.funLeft F2 B (ι r),
    fun r n => ((t.va r n).1 ∘ₗ LinearMap.funLeft B B (ι r), (t.va r n).2), t.g⟩
variable (B K Gk Gm Rc Ca Sc) in
/-- prev chains calls. cst fixes block symbols, dig symbols of Out; lnk sends 32 symbols of Out to a block, lx fetches them. -/
structure Tab where
  prev : Ca → Option Ca
  rk : Ca → ℕ
  down : ∀ x x', prev x = some x' → rk x' < rk x
  cst : Rc → Ca → Fin 68 → Option B
  dig : Rc → Ca → Fin 64 → Option B
  lnk : Rc → Ca → Fin 32 → Option (Ca × Fin 68)
  lx : Ca → Option Ca
  t : Tests B K Gk Gm Rc (Sy Ca) Sc
/-- UF0, s43, UF1, s44-47, LX0-3. -/
abbrev Fam := Fin 64 ⊕ Unit ⊕ Fin 64 ⊕ Fin 4 ⊕ Fin 4
noncomputable def tf {V : Type} (x : V) (y : Option (V ⊕ B)) : Af B K V := y.elim 0 fun y =>
  (Algebra.linearMap B K ∘ₗ (LinearMap.proj x - y.elim (fun v => LinearMap.proj v) 0), -algebraMap B K (y.elim 0 id))
theorem tf_ev {V : Type} (x : V) (y : Option (V ⊕ B)) (s) : ∃ b, (tf (K := K) x y).ev s = algebraMap B K b ∧
    (b = 0 ↔ ∀ z ∈ y, s x = z.elim s id) := by
  rcases y with _ | y | y
  exacts [⟨0, by simp [tf, Af.ev], by simp⟩, ⟨s x - s y, by simp [tf, Af.ev], by simp [sub_eq_zero]⟩,
    ⟨s x - y, by simp [tf, Af.ev, sub_eq_add_neg], by simp [sub_eq_zero]⟩]
theorem tf_one {V : Type} (x : V) (y : Option (V ⊕ B)) (s) : (tf (K := K) x y).ev s = 0 ↔ ∀ z ∈ y, s x = z.elim s id := by
  obtain ⟨b, e, h⟩ := tf_ev (K := K) x y s; rw [e, map_eq_zero, h]
theorem tf_sum {V U : Type} [Fintype U] {κ : U → K} (hκ : LinearIndependent B κ) (x : U → V) (y : U → Option (V ⊕ B)) (s) :
    (∑ u, κ u • tf (K := K) (x u) (y u)).ev s = 0 ↔ ∀ u, ∀ z ∈ y u, s (x u) = z.elim s id := by
  choose b e h using fun u => tf_ev (K := K) (x u) (y u) s
  have : (∑ u, κ u • tf (K := K) (x u) (y u)).ev s = ∑ u, κ u * algebraMap B K (b u) := by
    simp only [← e, Af.ev, Prod.fst_sum, Prod.snd_sum, LinearMap.sum_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply,
      smul_eq_mul, mul_add, sum_add_distrib]
  rw [this]
  exact ⟨fun a u => (h u).mp (packs0 hκ a u), fun a => sum_eq_zero fun u _ => by rw [(h u).mpr (a u), map_zero, mul_zero]⟩
def o32 (o : Fin 32) : Fin 68 := o.castLE (by norm_num)
def k8 (k : Fin 4) (u : Fin 8) : Fin 32 := ⟨8 * k + u, by omega⟩
theorem all8 {P : Fin 32 → Prop} : (∀ k u, P (k8 k u)) ↔ ∀ o, P o :=
  ⟨fun h o => by simpa only [k8, Nat.div_add_mod] using h ⟨o / 8, by omega⟩ ⟨o % 8, by omega⟩, fun h _ _ => h _⟩
namespace Tab
variable (T : Tab B K Gk Gm Rc Ca Sc) (κ : Fin 8 → K) (ub : Sc → Fin 2 → K)
noncomputable def form (r : Rc) (x : Ca) : Fam → Af B K (Sy Ca)
  | .inl p => tf (x, false, p.castAdd 4) ((T.cst r x (p.castAdd 4)).map .inr)
  | .inr (.inl _) => ∑ u : Fin 4, κ (u.castAdd 4) • tf (x, false, u.natAdd 64) ((T.cst r x (u.natAdd 64)).map .inr)
  | .inr (.inr (.inl p)) => tf (x, true, p.castAdd 4) ((T.dig r x p).map .inr)
  | .inr (.inr (.inr (.inl k))) => ∑ u, κ u • tf (x, true, o32 (k8 k u)) ((T.lnk r x (k8 k u)).map fun z => .inl (z.1, false, z.2))
  | .inr (.inr (.inr (.inr k))) => ∑ u, κ u • tf (x, false, o32 (k8 k u)) ((T.lx x).map fun y => .inl (y, true, o32 (k8 k u)))
structure Ties (r : Rc) (s : Sy Ca → B) : Prop where
  cst : ∀ x a, ∀ b ∈ T.cst r x a, s (x, false, a) = b
  dig : ∀ x p, ∀ b ∈ T.dig r x p, s (x, true, p.castAdd 4) = b
  lnk : ∀ x o, ∀ z ∈ T.lnk r x o, s (x, true, o32 o) = s (z.1, false, z.2)
  lx : ∀ x o, ∀ y ∈ T.lx x, s (x, false, o32 o) = s (y, true, o32 o)
variable {κ}
/-- The packed equations say the ties. -/
noncomputable abbrev hlin (hκ : LinearIndependent B κ) : HLin ga fun r s => T.Ties r s ∧ T.t.Hold ga ub r s where
  Bf := Fin 2
  Ve := Unit
  Cn := (Ca × Fam) ⊕ Sc
  ub := Sum.elim 0 ub
  a r := Sum.elim (fun z => T.form κ r z.1 z.2) (T.t.a r)
  γ := T.t.γ
  va r _ := T.t.va r
  g r := Sum.elim 0 fun e _ => T.t.g r e
  iff r s := by
    rw [Sum.forall]
    refine and_congr ?_ (forall_congr' fun e => by rw [Fintype.sum_unique (ι := Unit)]; rfl)
    simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, Prod.forall, Sum.forall, form, tf_one, tf_sum hκ,
      tf_sum (κ := fun u : Fin 4 => κ (u.castAdd 4)) (hκ.comp _ (Fin.castAdd_injective _ _)), Option.forall_mem_map, Sum.elim_inr,
      id, forall_const, forall_and]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨fun x => Fin.addCases (m := 64) (n := 4) (fun p y h => a x p y h) fun p y h => b x p y h, c,
      fun x => all8.mp fun k u z => d x k u z.1 z.2, fun x => all8.mp (e x)⟩,
      fun h => ⟨fun _ _ => h.cst _ _, fun _ _ => h.cst _ _, h.dig, fun _ _ _ _ _ => h.lnk _ _ _, fun _ _ _ => h.lx _ _⟩⟩
variable {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {Dom : Rc → Prop} {Good : Rc → Bd → Prop} {ga}
  (c : HL ga (blocks p) Dom Good)
def put (q : c.Ca → Ca) (pl : c.X → Ca × Fin 68) : c.X ⊕ c.Sg × Fin 32 → Sy Ca :=
  Sum.elim (fun x => ((pl x).1, false, (pl x).2)) fun z => (q ⟨z.1, Fin.last _⟩, true, o32 z.2)
/-- The table holds the circuit c: q places calls, one cell for calls on one prefix; each datum has one place; each constant and
each hash read is listed; the rest gives the test of c. -/
structure Has where
  q : c.Ca → Ca
  pl : Rc → c.X → Ca × Fin 68
  prev : ∀ x, T.prev (q x) = (c.prev x).map q
  cst : ∀ r z b, c.ptok r z = .inr b → T.cst r (q z.1) z.2 = some b
  dat : ∀ r z x, c.ptok r z = .inl (.inl x) → pl r x = (q z.1, z.2)
  hsh : ∀ r z g o, c.ptok r z = .inl (.inr (g, o)) → T.lnk r (q ⟨g, Fin.last _⟩) o = some (q z.1, z.2) ∨
    (z.2 = o32 o ∧ T.lx (q z.1) = some (q ⟨g, Fin.last _⟩))
  rest : ∀ r s, Dom r → T.Ties r s → T.t.Hold ga ub r s → c.P r (s ∘ put c q (pl r))
variable {T ub c} (m : T.Has ub c)
/-- It asks no more. -/
def Has.Exact : Prop := ∀ r u, Dom r → c.P r u → ∃ bl : Ca → Fin 68 → B, (∀ z, bl (m.q z.1) z.2 = (c.ptok r z).elim u id) ∧
  ∀ s, (∀ y a, s (y, false, a) = bl y a) → s ∘ put c m.q (m.pl r) = u → T.Ties r s ∧ T.t.Hold ga ub r s
theorem Has.out {bl : Ca → Fin 68 → B} {st} (ru : ∀ x, st x = (bl x, 0) + (T.prev x).elim 0 fun x' => p (st x')) {r u}
    (e : ∀ z, bl (m.q z.1) z.2 = (c.ptok r z).elim u id) (g o) :
    sym p bl st (m.q ⟨g, Fin.last _⟩, true, o32 o) = (blocks p).H (spell u (c.tok r g)) o :=
  c.out_eq (bl := bl ∘ m.q) (st := st ∘ m.q) (fun x => (ru _).trans (by rw [m.prev]; cases c.prev x <;> rfl)) g
    (by simp [spell, c.len_eq]) (fun i => funext fun a => (e (⟨g, i⟩, a)).trans (c.ptok_eq _ _ _ _)) o
section close
variable {J I A1 A2 T2 E σ Q H Rr Ep JK : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : Sys F2 B K J I A1 A2 T2 E σ Q} [Fintype H] [Fintype Rr] [Fintype Ep] [Fintype JK] {hw : H → Fin 68 → K}
  {h : Holds S p hw Rr Ep} {k : Fin S.cb} (L : Grid Ca (Fin 2) ((Ca × Fam) ⊕ Sc) h k JK) (hκ : LinearIndependent B κ)
/-- The weights of the slot. -/
noncomputable def Γ (T : Tab B K (Fin S.k) (Fin S.m) Rc Ca Sc) (r : Rc) : S.Gam := L.Γ T.prev ((T.hlin (gates S) 0 hκ).coef H r)
variable {T : Tab B K (Fin S.k) (Fin S.m) Rc Ca Sc} {c : HL (gates S) (blocks p) Dom Good} (m : T.Has ub c)
noncomputable def Has.slice (r : Rc) (Ω : A1 → T2 → K) : Bd := c.body r fun x => L.parse T.prev Ω (m.pl r x).1 (m.pl r x).2
/-- Solutions of the table's equations have good words; if it is exact, good data extend to a solution. -/
theorem Has.closure (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (hco : S.co k = L.co) (hU : S.U k = L.U)
    (hu : L.ub = Sum.elim (fun _ => 0) ub) {r : Rc} (hr : Dom r) :
    (∀ W, S.Eqs W k (T.Γ L hκ r) 0 → Good r (m.slice L r (S.word W k))) ∧ (m.Exact → ∀ d, Good r (c.body r d) →
      ∃ W0 : _ → Fin S.k → F2, ∀ W, (∀ x, W (L.pr x) = W0 x) → S.Eqs W k (T.Γ L hκ r) 0 ∧ m.slice L r (S.word W k) = c.body r d) := by
  obtain ⟨a, b⟩ := L.closure T.prev ((T.hlin (gates S) ub hκ).coef H r) hco ok tr hU
  have ts := fun bl st sel => (T.hlin (gates S) ub hκ).test p hw T.prev L.x0 r bl st sel
  rw [show (T.hlin (gates S) ub hκ).shape T.prev L.x0 = L.sh T.prev from congrArg (Shape.mk _ _ · _) hu.symm] at ts
  refine ⟨fun W e => ?_, fun ex d g => ?_⟩
  · obtain ⟨st, sel, ru, t⟩ := a W e
    obtain ⟨t1, t2⟩ := (ts _ _ _).mp t
    refine (c.iff r _ hr (m.out ru fun z => ?_)).mp (m.rest r _ hr t1 t2)
    rcases x : c.ptok r z with (y | ⟨g, o⟩) | y
    · simp only [Sum.elim_inl, Function.comp, put, m.dat _ _ _ x]; rfl
    · exact (m.hsh _ _ _ _ x).elim (fun y => (t1.lnk _ _ _ y).symm) fun y => y.1 ▸ t1.lx _ _ _ y.2
    · exact t1.cst _ _ _ (m.cst _ _ _ x)
  · obtain ⟨u, ru, rfl⟩ := c.run_exists r d
    obtain ⟨bl, e, f⟩ := ex r u hr ((c.iff r u hr ru).mpr g)
    obtain ⟨st, rs, -⟩ := runs_unique (p := p) (L.sh T.prev) T.rk T.down bl
    have rd : ∀ x, bl (m.pl r x).1 (m.pl r x).2 = u (.inl x) := fun x => by
      obtain ⟨z, y⟩ := c.located r x
      rw [m.dat _ _ _ y, e, y]; rfl
    obtain ⟨W0, w⟩ := b bl st 0 rs ((ts _ _ _).mpr (f _ (fun _ _ => rfl) (funext fun
      | .inl x => rd x
      | .inr z => (m.out rs e _ _).trans (ru _ _).symm)))
    exact ⟨W0, fun W x => ⟨(w W x).1, by rw [Has.slice, (w W x).2, funext rd]; rfl⟩⟩
end close
/-! Calls go to cells; the other cells are idle. -/
variable (T) (ι : Ca ↪ Ca')
noncomputable def cells : Tab B K Gk Gm Rc Ca' Sc where
  prev := Function.extend ι (fun x => (T.prev x).map ι) fun _ => none
  rk := Function.extend ι T.rk 0
  down y y' e := by
    by_cases x : ∃ x, ι x = y
    · obtain ⟨x, rfl⟩ := x
      rw [ι.injective.extend_apply] at e
      obtain ⟨x', a, rfl⟩ := Option.map_eq_some_iff.mp e
      simpa only [ι.injective.extend_apply] using T.down _ _ a
    · rw [Function.extend_apply' _ _ _ x] at e; cases e
  cst r := Function.extend ι (T.cst r) fun _ _ => none
  dig r := Function.extend ι (T.dig r) fun _ _ => none
  lnk r := Function.extend ι (fun x o => (T.lnk r x o).map (Prod.map ι id)) fun _ _ => none
  lx := Function.extend ι (fun x => (T.lx x).map ι) fun _ => none
  t := T.t.at fun _ => Prod.map ι id
theorem cells_at (x) : (T.cells ι).prev (ι x) = (T.prev x).map ι ∧ (T.cells ι).lx (ι x) = (T.lx x).map ι ∧ ∀ r,
    (T.cells ι).cst r (ι x) = T.cst r x ∧ (T.cells ι).dig r (ι x) = T.dig r x ∧
    (T.cells ι).lnk r (ι x) = fun o => (T.lnk r x o).map (Prod.map ι id) := by
  simp only [cells, ι.injective.extend_apply, and_self, implies_true]
theorem cells_ties {r s} : (T.cells ι).Ties r s ↔ T.Ties r (s ∘ Prod.map ι id) := by
  refine ⟨fun h => ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩, fun h => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := h.cst (ι x); rwa [((T.cells_at ι x).2.2 r).1] at this
  · have := h.dig (ι x); rwa [((T.cells_at ι x).2.2 r).2.1] at this
  · have := h.lnk (ι x); simp only [cells_at, Option.forall_mem_map] at this; exact this
  · have := h.lx (ι x); simp only [cells_at, Option.forall_mem_map] at this; exact this
  all_goals
    intro y
    rcases Classical.em (∃ x, ι x = y) with ⟨x, rfl⟩ | x
    · simp only [cells_at, Option.forall_mem_map]
      first | exact h.cst x | exact h.dig x | exact h.lnk x | exact h.lx x
    · simp only [cells, Function.extend_apply' _ _ _ x]; nofun
variable {T}
noncomputable def Has.cells : (T.cells ι).Has ub c where
  q x := ι (m.q x)
  pl r x := Prod.map ι id (m.pl r x)
  prev x := by rw [(T.cells_at ι _).1, m.prev, Option.map_map]; rfl
  cst r z b x := by simp only [cells_at, m.cst r z b x]
  dat r z x y := congrArg (Prod.map ι id) (m.dat r z x y)
  hsh r z g o x := (m.hsh r z g o x).imp (fun y => by simp only [cells_at, y]; rfl) (And.imp_right fun y => by simp only [cells_at, y]; rfl)
  rest r s d a b := by convert m.rest r _ d ((T.cells_ties ι).mp a) b using 1; funext v; cases v <;> rfl
theorem Has.cells_exact (x : m.Exact) : (m.cells ι).Exact := fun r u d a => by
  obtain ⟨bl, e, f⟩ := x r u d a
  have i := ι.injective.extend_apply bl 0
  refine ⟨Function.extend ι bl 0, fun z => (congrFun (i _) _).trans (e z), fun s b y => ?_⟩
  exact (f (s ∘ Prod.map ι id) (fun y a => (b _ _).trans (congrFun (i _) _)) (Eq.trans (by
    funext v; cases v <;> rfl) y)).imp_left (T.cells_ties ι).mpr
/-! Fixed zeros may keep any weights. -/
variable (T) (δ : Rc → Sc → (Ca × Fin 68 → B) →ₗ[B] K) (δ' : Rc → Fin 2 → (Ca × Fin 68 → B) →ₗ[F2] K)
noncomputable def zs (r : Rc) : (Sy Ca → B) →ₗ[B] Ca × Fin 68 → B :=
  LinearMap.pi fun z => if T.cst r z.1 z.2 = some 0 then LinearMap.proj (z.1, false, z.2) else 0
noncomputable def keep : Tab B K Gk Gm Rc Ca Sc :=
  {T with t := {T.t with a := fun r e => ((T.t.a r e).1 + δ r e ∘ₗ T.zs r, (T.t.a r e).2)
                         γ := fun r φ => T.t.γ r φ + δ' r φ ∘ₗ (T.zs r).restrictScalars F2}}
variable {T}
theorem Ties.keep {r s} (h : T.Ties r s) : (T.keep δ δ').t.Hold ga ub r s ↔ T.t.Hold ga ub r s := by
  have : T.zs r s = 0 := funext fun z => by
    rw [zs, LinearMap.pi_apply]; split_ifs with e; exacts [h.cst _ _ _ e, rfl]
  simp [Tests.Hold, Tab.keep, Af.ev, this]
noncomputable def Has.keep : (T.keep δ δ').Has ub c :=
  {m with rest := fun r s d a b => m.rest r s d ⟨a.1, a.2, a.3, a.4⟩ ((Ties.keep (T := T) δ δ' ⟨a.1, a.2, a.3, a.4⟩).mp b)}
theorem Has.keep_exact (x : m.Exact) : (m.keep δ δ').Exact := fun r u d a => (x r u d a).imp fun _ => And.imp_right
  fun f s b y => let ⟨a, t⟩ := f s b y; ⟨⟨a.1, a.2, a.3, a.4⟩, (a.keep δ δ').mpr t⟩
end Tab
end LoggedLedger
