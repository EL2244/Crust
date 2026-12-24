import Isa.Sym.Rel
import Isa.Sym.Sound
import Isa.Reach
/-! # Soundness of `checkR` -/
namespace Isa.Sym
open Core X86
set_option linter.deprecated false

theorem Trie.all_getC {α : Type} {f : α → Bool} : ∀ {t : Trie α} {k v}, t.all f = true → t.getC k = some v → f v = true
  | .nil, _, _, _, h => by cases h
  | .node x l r, k, v, a, h => by
    simp only [Trie.all, Bool.and_eq_true] at a
    simp only [Trie.getC] at h
    cases h1 : Nat.beq k 1 <;> simp only [h1, cond_true, cond_false] at h
    · cases h2 : Nat.beq (Nat.land k 1) 0 <;> simp only [h2, cond_true, cond_false] at h
      · exact all_getC a.2 h
      · exact all_getC a.1.2 h
    · subst h; exact a.1.1

theorem Trie.all_get {α : Type} {f : α → Bool} {t : Trie α} {k v} (a : t.all f = true) (h : t.get k = some v) : f v = true :=
  Trie.all_getC a (by rwa [Trie.get, Trie.getR_eq] at h)

section
variable {σ τ : Nat → W} {k : Nat} (h : ∀ i, i < k → τ i = σ i)
include h

theorem atom_agree {a : Atom} (ha : a.lt k = true) : a.eval τ = a.eval σ := by
  cases a with
  | c v => rfl
  | n i => exact h i (by simpa [Atom.lt] using ha)

theorem catNat_agree : ∀ {l : List Slice}, slicesBelow k l = true → catNat τ l = catNat σ l
  | [], _ => rfl
  | s :: r, a => by
    simp only [slicesBelow, List.all_cons, Bool.and_eq_true] at a
    rw [catNat, catNat, atom_agree h a.1, catNat_agree (l := r) a.2]

theorem SV.agree {env β π v w} (b : v.below k = true) (i : SV.Is ⟨env, β, σ, π⟩ v w) : SV.Is ⟨env, β, τ, π⟩ v w := by
  cases v with
  | n j => exact i.trans (h j (by simpa [SV.below] using b)).symm
  | cat l => simp only [SV.Is, catEval] at i ⊢; rw [catNat_agree h b]; exact i
  | lazy o x y z =>
    simp only [SV.below, Bool.and_eq_true] at b
    simp only [SV.Is, catEval] at i ⊢
    rw [catNat_agree h b.1.1, catNat_agree h b.1.2, catNat_agree h b.2]; exact i
  | _ => exact i

theorem atoms_agree {l : List Atom} (a : l.all (·.lt k) = true) : l.map (·.eval τ) = l.map (·.eval σ) :=
  List.map_inj_left.2 fun x hx => atom_agree h (List.all_eq_true.1 a x hx)
end

theorem chain_le {base : Nat} : ∀ {rev next}, Chain base rev next → base ≤ next
  | [], _, c => Nat.le_of_eq c.symm
  | _ :: _, _, c => by have := chain_le c.2; have := c.1; omega

/-- Two valuations of a program that does not call `f`. -/
theorem nodes_agree {F F' : Calls} {f base : Nat} {σ τ : Nat → W} (hF : ∀ g, g ≠ f → F'.fn g = F.fn g)
    (h0 : ∀ i, i < base → τ i = σ i) : ∀ {rev next}, Chain base rev next →
    (rev.all fun e => notCall f e.2 && e.2.atoms.all (·.lt e.1)) = true →
    (∀ e ∈ rev, e.2.Sat F σ e.1) → (∀ e ∈ rev, e.2.Sat F' τ e.1) → ∀ i, i < next → τ i = σ i
  | [], _, c, _, _, _ => c ▸ h0
  | (j, s) :: r, next, c, a, h1, h2 => by
    simp only [List.all_cons, Bool.and_eq_true] at a
    have ih := nodes_agree hF h0 c.2 a.2 (fun e he => h1 e (List.mem_cons_of_mem _ he)) (fun e he => h2 e (List.mem_cons_of_mem _ he))
    intro i hi
    by_cases lt : i < j
    · exact ih i lt
    have s1 := h1 _ (List.mem_cons_self ..)
    have s2 := h2 _ (List.mem_cons_self ..)
    have n := c.1
    have at_ := a.1.2
    cases s with
    | op o x y z =>
      simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at at_
      obtain rfl : i = j := by simp only [Stmt.width] at n; omega
      rw [s1, s2, atom_agree ih at_.1, atom_agree ih at_.2.1, atom_agree ih at_.2.2.1]
    | cat l =>
      obtain rfl : i = j := by simp only [Stmt.width] at n; omega
      rw [s1, s2, catEval, catEval, catNat_agree ih (by simpa [Stmt.atoms, slicesBelow] using at_)]
    | sel x alts =>
      simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at at_
      obtain rfl : i = j := by simp only [Stmt.width] at n; omega
      rw [s1, s2, atom_agree ih at_.1]
      refine atom_agree ih ?_
      rw [List.getD_eq_getElem?_getD]
      cases e : alts[(x.eval σ).toNat]? with
      | none => rfl
      | some y => exact List.all_eq_true.1 at_.2 y (List.mem_of_getElem? e)
    | app g args m =>
      simp only [Stmt.width] at n
      obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
      rw [s1 d (by omega), s2 d (by omega), atoms_agree ih (l := args) at_, hF g (by simpa [notCall] using a.1.1)]
    | assert x => simp only [Stmt.width] at n; omega

/-- `F'` is `F` but for the functions in `rel`, which are any that satisfy `R`. -/
structure Admits (F : Calls) (rel : List Nat) (R : Nat → List W → List W → Prop) (F' : Calls) : Prop where
  pre : F'.pre = F.pre
  same : ∀ f, f ∉ rel → F'.fn f = F.fn f
  rel : ∀ f ∈ rel, ∀ a, R f a (F'.fn f a)

/-- The contract of `u` holds with results that are related to the first `u.nArg` inputs. -/
def Use.ValidR (env : Env) (p : Program) (F : Calls) (R : Nat → List W → List W → Prop) (u : Use) : Prop :=
  Isa.ValidR env p u.c (fun x => F.pre u.f (x.take u.nArg)) (fun x y => R u.f (x.take u.nArg) y)

section
variable {env : Env} {g : Cfg} {F : Calls} {rel : List Nat} {R : Nat → List W → List W → Prop}

/-- The machine follows the symbolic run for some choice of the related functions; `N` gives the nodes. -/
def FollowsR (env : Env) (g : Cfg) (F : Calls) (rel : List Nat) (R : Nat → List W → List W → Prop) (S S' : St) : Prop :=
  S.B.le S'.B ∧ ∀ (N : Calls → Nat → W) β π s0, Layout env g.p g.c β → DataIn g.p β s0.mem →
    (∀ F1 F2 i, i < S.B.base → N F1 i = N F2 i) → (∀ F', Admits F rel R F' → S'.B.Holds F' (N F')) →
    ∀ F1 s u, Admits F rel R F1 → S.Rel ⟨env, β, N F1, π⟩ g s0 s →
      ∃ F2 n s' tr, Admits F rel R F2 ∧ run env n u s = some (s', tr) ∧ S'.Rel ⟨env, β, N F2, π⟩ g s0 s' ∧
        ∀ e ∈ tr, Event.Safe β g.rs e

theorem FollowsR.of {S S'} (h : ∀ F', Admits F rel R F' → Follows env g F' S S') (A : Admits F rel R F) :
    FollowsR env g F rel R S S' :=
  ⟨(h F A).1, fun N β π s0 L D _ H F1 s u A1 Rl => by
    obtain ⟨_, _, T, _, k⟩ := h F1 A1
    obtain ⟨n, s', a, b, c⟩ := k ⟨env, β, N F1, π⟩ s0 s u rfl L D (H F1 A1) Rl
    exact ⟨F1, n, s', _, A1, a, b, c⟩⟩

theorem stepUse_rel {u : Use} {S S' : St} (G : g.WF env F) (hf : u.f ∈ rel) (hu : u.ValidR env g.p F R)
    (hr : S.rip = .code u.c.entry) (fresh : freshCall g u S = true) (e : stepUse g u S = some S') :
    FollowsR env g F rel R S S' := by
  simp only [freshCall] at fresh
  simp only [stepUse, stepUseAt] at e
  generalize basesOf g u S = μ at e fresh
  split at e
  case isFalse => cases e
  rename_i hl
  split at e
  · cases e
  rename_i a B1 e1
  split at e
  · cases e
  rename_i args B2 e2
  split at e
  · cases e
  rename_i lk B3 e3
  split at e
  · cases e
  rename_i regs e4
  split at e
  · cases e
  rename_i m B5 e5
  cases e
  simp only [e1, e2, e3, Bool.and_eq_true] at fresh
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := fresh
  obtain ⟨l2, s2⟩ := argAtoms_sound e2
  obtain ⟨l3, -⟩ := addLeaks_sound env e3
  have l1 := matchPre_le e1
  have l4 := Bld.le_push B3 (.app u.f args u.nOut)
  have l5 := putCells_le e5
  refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans l3 (Bld.le_trans l4 l5))), ?_⟩
  intro N β π s0 Lay D hin HN F1 s orc A1 Rl
  let cx : Ctx := ⟨env, β, N F1, π⟩
  have H4 := l5.2 _ _ (HN F1 A1)
  have H3 := l4.2 _ _ H4
  have H2 := l3.2 _ _ H3
  have H1 := l2.2 _ _ H2
  have Rm := Rl.mem
  rw [G.rs] at Rm e5
  obtain ⟨x, hx, hp⟩ := matchPre_list (cx := cx) Rl.code G.nData hl Rl.regs Rm e1 H1
  have hargs : args.map (·.eval (N F1)) = x.take u.nArg := by simpa using s2 F1 cx x H2 hx
  have ok := H4.push.2
  simp only [Stmt.Ok, hargs, A1.pre] at ok
  have hrip : s.rip = env.sym (.code u.c.entry) := by have := Rl.rip; rwa [hr] at this
  obtain ⟨n, s', tr, y, hrun, post, hR, safe⟩ := hu (μ.β g.p.data.length β) x s orc (layoutOk_sound hl Lay)
    ⟨hrip, μ.dataIn (Rm.data G.regions Lay.lay D), hp⟩ ok
  let F2 : Calls := ⟨fun f a => if f = u.f ∧ a = x.take u.nArg then y else F1.fn f a, F1.pre⟩
  have other : ∀ f, f ≠ u.f → F2.fn f = F1.fn f := fun f hne => funext fun a => by simp [F2, hne]
  have A2 : Admits F rel R F2 := ⟨A1.pre, fun f hn => (other f fun e => hn (e ▸ hf)).trans (A1.same f hn), fun f hm a => by
    simp only [F2]
    split
    · rename_i c; rw [c.1, c.2]; exact hR
    · exact A1.rel f hm a⟩
  let cx2 : Ctx := ⟨env, β, N F2, π⟩
  have H' := HN F2 A2
  have K4 := l5.2 _ _ H'
  have ag : ∀ i, i < B3.next → N F2 i = N F1 i :=
    nodes_agree other (fun i hi => hin _ _ i (by rw [← l1.1, ← l2.1, ← l3.1]; exact hi)) B3.inv.chain b5
      (fun e he => (H3 e he).1) (fun e he => (l4.2 _ _ K4 e he).1)
  have R2 : S.Rel cx2 g s0 s := ⟨by rw [hr]; exact hrip,
    ⟨fun l v e => ⟨SV.agree ag (Trie.all_get b1 e) (Rl.regs.some l v e).1, (Rl.regs.some l v e).2⟩, Rl.regs.none⟩,
    ⟨fun b k c f e => by
      obtain ⟨w, h1, h2⟩ := Rl.mem.bytes b k c f e
      refine ⟨w, SV.agree ag ?_ h1, h2⟩
      unfold SMem.raw at e
      cases et : S.mem.cells.get b with
      | none => simp [et] at e
      | some t =>
        have := Trie.all_get b2 et
        exact Trie.all_get (v := (c, f)) this (by simpa [et] using e),
     Rl.mem.frame, Rl.mem.flag, Rl.mem.present⟩, Rl.code⟩
  have Rm2 := R2.mem
  rw [G.rs] at Rm2
  have hx2 : ∀ i v, a.get i = some v → i < x.length ∧ v.Is cx2 (x.getD i 0) := fun i v e =>
    ⟨(hx i v e).1, SV.agree ag (Trie.all_get b3 e) (hx i v e).2⟩
  have sat := K4.push.1
  simp only [Stmt.Sat, atoms_agree ag b4, hargs, F2, and_self, ite_true] at sat
  have pv : ∀ {v w}, Val.Is env (μ.β g.p.data.length β) x y v w →
      (postVal g.nData μ a B3.next u.nOut v).Is cx2 w := fun h => postVal_sound (cx := cx2) R2.code hx2 sat (G.nData ▸ h)
  refine ⟨F2, n, s', tr, A2, hrun, ⟨pv post.rip, ?_, ?_, R2.code⟩, fun ev hev => G.rs ▸ layoutOk_safe hl (safe ev hev)⟩
  · exact postRegs_sound e4 R2.regs (fun k v hv => pv (post.places _ hv)) post.regs
  · show SMem.Rel cx2 g.rs s0.mem m s'.mem
    rw [G.rs]
    refine putCells_sound (cx := cx2) Lay.lay Rm2 (fun y hy => ?_) (fun ad => ?_) e5 H'
    · obtain ⟨b, k, w⟩ := y
      obtain ⟨v, hv, rfl⟩ := mem_postCells.1 hy
      obtain ⟨w, iw, cw⟩ := post.places _ hv
      exact ⟨w, pv iw, cw⟩
    · rcases post.mem ad with h | ⟨r, hr, _, o, hh, ea, v, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, o, hh, ea, _, mem_postCells.2 ⟨v, hv, rfl⟩⟩

theorem Use.Valid.admits {p u F'} (h : Use.Valid env p F u) (A : Admits F rel R F') (hn : u.f ∉ rel) : Use.Valid env p F' u := by
  unfold Use.Valid at h ⊢
  rw [A.pre, A.same _ hn]; exact h

theorem FollowsR.trans {S1 S2 S3 : St} (k1 : FollowsR env g F rel R S1 S2) (k2 : FollowsR env g F rel R S2 S3) :
    FollowsR env g F rel R S1 S3 := by
  obtain ⟨l1, k1⟩ := k1
  obtain ⟨l2, k2⟩ := k2
  refine ⟨Bld.le_trans l1 l2, fun N β π s0 L D hin H F1 s u A1 Rl => ?_⟩
  obtain ⟨F2, n1, s1, t1, A2, r1, R1, a1⟩ := k1 N β π s0 L D hin (fun F' A' => l2.2 _ _ (H F' A')) F1 s u A1 Rl
  obtain ⟨F3, n2, s2, t2, A3, r2, R2, a2⟩ := k2 N β π s0 L D (l1.1 ▸ hin) H F2 s1 (fun t => u (t + n1)) A2 R1
  exact ⟨F3, n2 + n1, s2, _, A3, run_append env n1 n2 u s s1 s2 _ _ r1 r2, R2, fun e he => (List.mem_append.1 he).elim (a1 e) (a2 e)⟩

theorem stepRP_sound {uses : Trie (List Use)} (G : ∀ F, g.WF env F) (A : Admits F rel R F)
    (hu : ∀ i l, uses.get i = some l → ∀ u ∈ l, if u.f ∈ rel then u.ValidR env g.p F R else u.Valid env g.p F)
    {S : St} {Gd : Guard} {x : St × Guard} (e : stepRP g uses rel S Gd = some x) : FollowsR env g F rel R S x.1 := by
  unfold stepRP at e
  split at e
  case h_2 => cases e
  rename_i i hr
  split at e
  · rename_i u μ hp
    split at e
    case isFalse => cases e
    rename_i k
    split at e
    · cases e
    rename_i S' e1
    rw [guardWith_fst e]
    obtain ⟨l, hl, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨m, rfl, ok⟩ := pickAt_spec hp
    have e1' : stepUse g u S = some S' := by rw [stepUse, ite_eq_left ok]; exact e1
    have := hu i l hl u m
    split at this
    · rename_i hf; exact stepUse_rel (G F) hf this (k.1 ▸ hr) (k.2 hf) e1'
    · rename_i hf; exact FollowsR.of (fun F' A' => stepUse_sound (G F') (this.admits A' hf) (k.1 ▸ hr) e1') A
  · split at e
    · cases e
    rename_i ins hi
    split at e
    · cases e
    rename_i μ hs
    split at e
    · cases e
    rename_i S' e1
    rw [guardWith_fst e]
    exact FollowsR.of (fun F' _ => stepMicro_sound (G F') hr ((G F).code i ▸ hi) hs e1) A

theorem runRG_sound {uses : Trie (List Use)} (G : ∀ F, g.WF env F) (A : Admits F rel R F)
    (hu : ∀ i l, uses.get i = some l → ∀ u ∈ l, if u.f ∈ rel then u.ValidR env g.p F R else u.Valid env g.p F) :
    ∀ {n : Nat} {S : St} {Gd : Guard} {x : St × Guard}, runRG g uses rel n S Gd = some x → FollowsR env g F rel R S x.1
  | 0, S, _, _, e => by cases e; exact FollowsR.of (fun _ _ => Follows.refl ..) A
  | n + 1, S, Gd, x, e => by
    simp only [runRG] at e
    split at e
    · cases e
    rename_i y e1
    refine FollowsR.trans ?_ (runRG_sound G A hu e)
    unfold stepRG at e1
    split at e1
    · rename_i e2; cases e1; exact stepRP_sound G A hu e2
    · split at e1
      · split at e1
        · cases e1
        · exact (FollowsR.of (fun F' _ => prepare_follows env g F' Gd S) A).trans (stepRP_sound G A hu e1)
      · cases e1

theorem runR_sound {uses : Trie (List Use)} (G : ∀ F, g.WF env F) (A : Admits F rel R F)
    (hu : ∀ i l, uses.get i = some l → ∀ u ∈ l, if u.f ∈ rel then u.ValidR env g.p F R else u.Valid env g.p F) :
    ∀ {n : Nat} {S S' : St}, runR g uses rel n S = some S' → FollowsR env g F rel R S S'
  | 0, S, _, e => by cases e; exact FollowsR.of (fun _ _ => Follows.refl ..) A
  | n + 1, S, S', e => by
    simp only [runR] at e
    split at e
    · cases e
    rename_i S1 e1
    have one : FollowsR env g F rel R S S1 := by
      unfold stepR at e1
      split at e1
      case h_2 => cases e1
      rename_i i hr
      split at e1
      · rename_i u hp
        split at e1
        case isFalse => cases e1
        rename_i k
        obtain ⟨l, hl, hp⟩ := Option.bind_eq_some_iff.1 hp
        have := hu i l hl u (pickUse_mem hp)
        split at this
        · rename_i hf; exact stepUse_rel (G F) hf this (k.1 ▸ hr) (k.2 hf) e1
        · rename_i hf; exact FollowsR.of (fun F' A' => stepUse_sound (G F') (this.admits A' hf) (k.1 ▸ hr) e1) A
      · split at e1
        · cases e1
        rename_i ins hi
        split at e1
        · cases e1
        rename_i μ hs
        exact FollowsR.of (fun F' _ => stepMicro_sound (G F') hr ((G F).code i ▸ hi) hs e1) A
    obtain ⟨l1, k1⟩ := one
    obtain ⟨l2, k2⟩ := runR_sound G A hu e
    refine ⟨Bld.le_trans l1 l2, fun N β π s0 L D hin H F1 s u A1 Rl => ?_⟩
    obtain ⟨F2, n1, s1, t1, A2, r1, R1, a1⟩ := k1 N β π s0 L D hin (fun F' A' => l2.2 _ _ (H F' A')) F1 s u A1 Rl
    obtain ⟨F3, n2, s2, t2, A3, r2, R2, a2⟩ := k2 N β π s0 L D (l1.1 ▸ hin) H F2 s1 (fun t => u (t + n1)) A2 R1
    exact ⟨F3, n2 + n1, s2, _, A3, run_append env n1 n2 u s s1 s2 _ _ r1 r2, R2, fun e he => (List.mem_append.1 he).elim (a1 e) (a2 e)⟩
end

theorem validR_of_code {env p c} {P : List W → Prop} {R : List W → List W → Prop}
    (V : ∀ β x s u, CodeOk env β → Layout env p c β → c.Pre env p β x s → P x →
      ∃ n s' tr y, run env n u s = some (s', tr) ∧ c.Post env p β x y s s' ∧ R x y ∧ ∀ e ∈ tr, Event.Safe β (c.all p) e)
    (k : small p c = true) : ValidR env p c P R := by
  simp only [small, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at k
  obtain ⟨⟨⟨⟨⟨kd, kr⟩, ka⟩, kp⟩, kq⟩, ke⟩ := k
  have dlt : ∀ j d, p.data[j]? = some d → j < codeBase := fun j d e =>
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 kd
  have all : ∀ r ∈ c.all p, r.base < codeBase := fun r m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem m
      simpa using dlt i d e
    · exact kr r m
  intro β x s u L Pr hP
  have h : ∀ b, b < codeBase → withCode env β b = β b := fun b hb => ite_eq_left hb
  have h' : ∀ b, b < codeBase → β b = withCode env β b := fun b hb => (h b hb).symm
  obtain ⟨n, s', tr, y, hr, po, hR, sf⟩ := V (withCode env β) x s u (withCode_ok env β)
    ⟨fun j d e => by rw [h j (dlt j d e)]; exact L.data j d e,
     fun r m => by rw [h _ (all r m)]; exact L.nowrap r m,
     fun a m => by rw [h _ (ka a m)]; exact L.align a m,
     fun r m r' m' => by rw [h _ (all r m), h _ (all r' m')]; exact L.sep r m r' m'⟩
    ⟨Pr.rip, fun j d e o ho => by rw [Sym.addr_congr h (dlt j d e)]; exact Pr.data j d e o ho,
     fun e m => place_congr h all (kp e m) (Pr.places e m)⟩ hP
  refine ⟨n, s', tr, y, hr, ⟨val_congr h' ke po.rip, fun e m => place_congr h' all (kq e m) (po.places e m), po.regs,
    fun a => ?_⟩, hR, fun e m => ?_⟩
  · rcases po.mem a with q | ⟨r, m, w, o, hh, ea, q⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, m, w, o, hh, by rw [ea, Sym.addr_congr h (kr r m)], q⟩
  · rcases sf e m with q | ⟨r, m, o, q1, q2, q3, q4⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, m, o, q1, q2, by rw [q3, Sym.addr_congr h (all r m)], q4⟩


/-- If the executor accepts a job whose callees in `rel` are known by relations only, the code meets the
returned contract: it terminates without fault, touches only the named memory, and computes the returned word
function for some callees that satisfy the relations. -/
theorem checkR_sound {env : Env} {p : Program} {j : Job} {c : Contract} {fn : Fn} {F : Calls} {rel R}
    (hl : Loaded env p) (h : checkR p j rel = some (c, fn)) (A : Admits F rel R F)
    (hu : ∀ u ∈ j.uses, if u.f ∈ rel then u.ValidR env p F R else u.Valid env p F) :
    ValidR env p c (fun x => ∀ F', Admits F rel R F' → fn.Pre F' x) (fun x y => ∃ F', Admits F rel R F' ∧ y = fn.eval F' x) := by
  unfold checkR at h
  split at h
  case isFalse => cases h
  rename_i h0
  split at h
  · cases h
  rename_i S0 e0
  split at h
  · cases h
  rename_i x er
  split at h
  case h_2 => cases h
  rename_i r ef
  split at h
  case isFalse => cases h
  rename_i sm
  cases h
  obtain ⟨S, Gd⟩ := x
  replace ef : j.finish S (Gd.hide S) = some (c, fn) := by
    unfold Job.finishG at ef
    split at ef
    · rename_i r' e
      split at ef
      · cases ef; exact e
      · cases ef
    · cases ef
  unfold Job.init at e0
  split at e0
  · cases e0
  rename_i regs m ei
  cases e0
  unfold Job.finish at ef
  split at ef
  · cases ef
  rename_i outs B eo
  simp only [] at ef
  split at ef
  case isFalse => cases ef
  rename_i k
  simp only [Bool.and_eq_true] at k
  cases ef
  refine validR_of_code (fun β x s u K L P hP => ?_) sm
  generalize hfn : (⟨j.nArg, B.body, outs⟩ : Fn) = fn at hP ⊢
  have G : ∀ F, ({ j with uses := [] }.cfg p).WF env F := fun F =>
    ⟨hl, rfl, fun i => Trie.get_ofList _ i, rfl, rfl, h0, fun i l e u h => (nomatch usesTrie_get e u h), rfl⟩
  obtain ⟨l1, fol⟩ := runRG_sound G A (fun i l e u h => hu u (usesTrie_get e u h)) er
  obtain ⟨l2, so⟩ := outAtoms_sound eo
  have base : B.base = j.nArg := l2.1.trans l1.1
  have nIn : fn.nIn = j.nArg := by rw [← hfn]
  have body : fn.body = B.body := by rw [← hfn]
  have wf : wfBody fn.nIn fn.body = true := by rw [← hfn]; exact k.1.1
  have HH : ∀ F', Admits F rel R F' → B.Holds F' (fn.nodes F'.fn x) := fun F' A' =>
    B.holds_of_sat (base ▸ nIn ▸ body ▸ fn.nodes_sat F' x wf) (body ▸ hP F' A')
  have II : ∀ F' : Calls, Ctx.Inputs ⟨env, β, fn.nodes F'.fn x, fun i => x.getD i 0⟩ j.nArg x := fun F' =>
    ⟨fun i hi => fn.nodes_in F' x i (nIn ▸ hi), fun _ => rfl⟩
  have L' : Layout env p j.skeleton β := ⟨L.data, L.nowrap, L.align, L.sep⟩
  obtain ⟨R0, M0⟩ := initPre_sound (rs := j.skeleton.all p) (s := s) (II F) ei P.places
    ⟨fun l v e => by simp at e, fun _ _ => rfl⟩ (SMem.init_sound h0 P.data)
  obtain ⟨F, n, s', tr, A', hr, R, safe⟩ := fol (fun F' => fn.nodes F'.fn x) β (fun i => x.getD i 0) s L' P.data
    (fun F1 F2 i hi => ((II F1).arg i hi).trans ((II F2).arg i hi).symm) (fun F' A' => l2.2 _ _ (HH F' A')) F s u A
    ⟨P.rip, R0, M0, K⟩
  let cx : Ctx := ⟨env, β, fn.nodes F.fn x, fun i => x.getD i 0⟩
  have I := II F
  have H := HH F A'
  have ev : fn.eval F x = outs.map (·.eval cx.σ) := by
    show fn.outs.map _ = _
    rw [show fn.outs = outs by rw [← hfn]]
  refine ⟨n, s', tr, _, hr, ⟨toVal_sound I R.rip, fun e he => ?_, fun l hn => ?_, ?_⟩, ⟨F, A', rfl⟩, safe⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨k, v, h1, h2, h3⟩ := so F cx 0 H e he
      refine place_is (cx := cx) R h2 fun w hw => ?_
      rw [h1, Nat.zero_add, ev]
      exact h3 w hw
    · obtain ⟨v, h1, h2⟩ := restPost_spec he
      refine place_is (cx := cx) R h1 fun w hw => ?_
      rw [h2]
      split
      · trivial
      · exact toVal_sound I hw
  · cases e : S.regs.get l with
    | none => exact R.regs.none l e
    | some v =>
      obtain ⟨val, hv⟩ := post_covers (k := j.nArg) (hide := Gd.hide S) (outs := j.outs) (pl := .reg l) e
        (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_range.2 (R.regs.some l v e).2, rfl⟩))
      exact absurd hv (hn val)
  · refine SMem.Rel.post_mem (cx := cx) R.mem fun y hy => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (R.mem.present y.1 y.2 hy)
    exact post_covers (pl := .cell y.1 y.2) hv (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))

end Isa.Sym
