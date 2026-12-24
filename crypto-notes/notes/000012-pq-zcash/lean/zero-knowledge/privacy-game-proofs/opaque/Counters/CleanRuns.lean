import Game.ReadBirthday
import Game.RecursiveRuns
import Mathlib.Topology.LocallyConstant.Basic
/-! # Plays on terms whose output is false unless two points that they read have one value -/
namespace Hide
variable {τ : Type} [DecidableEq τ] {ω ω' : K τ Nat → Nat} {N : Nat}
mutual
/-- the points read to evaluate a term -/
def Tm.pts (ω : K τ Nat → Nat) : Tm τ → List (K τ Nat)
  | .w _ => [] | .atom i => [.atom i] | .h t a => .call t (Tm.evs ω a) :: Tm.ptss ω a
def Tm.ptss (ω : K τ Nat → Nat) : List (Tm τ) → List (K τ Nat) | [] => [] | x :: a => x.pts ω ++ Tm.ptss ω a
end
omit [DecidableEq τ] in
mutual
theorem Tm.loc : ∀ x : Tm τ, (x.pts ω).length ≤ x.sz ∧ ((∀ c ∈ x.pts ω, ω' c = ω c) → x.ev ω' = x.ev ω ∧ x.pts ω' = x.pts ω)
  | .w _ => ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | .atom _ => ⟨by simp [Tm.pts, Tm.sz], fun h => ⟨h _ (.head _), rfl⟩⟩
  | .h t a => ⟨by have := (Tm.locs a).1; simp only [Tm.pts, Tm.sz, List.length_cons]; omega, fun h => by
      have := (Tm.locs a).2 fun c m => h c (.tail _ m)
      simp only [Tm.ev, Tm.pts, this, and_true]; exact h _ (.head _)⟩
theorem Tm.locs : ∀ a : List (Tm τ), (Tm.ptss ω a).length ≤ Tm.szs a ∧
    ((∀ c ∈ Tm.ptss ω a, ω' c = ω c) → Tm.evs ω' a = Tm.evs ω a ∧ Tm.ptss ω' a = Tm.ptss ω a)
  | [] => ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | x :: a => ⟨by have := (Tm.loc x).1; have := (Tm.locs a).1; simp only [Tm.ptss, Tm.szs, List.length_append]; omega, fun h => by
      simp only [Tm.evs, Tm.ptss, (Tm.loc x).2 fun c m => h c (List.mem_append_left _ m),
        (Tm.locs a).2 fun c m => h c (List.mem_append_right _ m), and_self]⟩
end
def Play.reads (ω : K τ Nat → Nat) : Play τ → List (K τ Nat)
  | .ret _ => [] | .ask t a k => .call t a :: (k (ω (.call t a))).reads ω
  | .shw x k | .dec x k => x.pts ω ++ (k (x.ev ω)).reads ω
  | .test x y k => x.pts ω ++ (y.pts ω ++ (k (x.ev ω = y.ev ω)).reads ω)
omit [DecidableEq τ] in
theorem Play.reads_loc (p : Play τ) : (∀ c ∈ p.reads ω, ω' c = ω c) → p.reads ω' = p.reads ω := by
  induction p with
  | ret => exact fun _ => rfl
  | ask t a k ih => intro h; simp only [reads, h _ (.head _), ih _ fun c m => h c (.tail _ m)]
  | shw x k ih | dec x k ih =>
    intro h; simp only [reads, x.loc.2 fun c m => h c (List.mem_append_left _ m), ih _ fun c m => h c (List.mem_append_right _ m)]
  | test x y k ih =>
    intro h; simp only [reads, List.forall_mem_append] at h ⊢; simp only [x.loc.2 h.1, y.loc.2 h.2.1, ih _ h.2.2]
omit [DecidableEq τ] in
theorem Play.reads_len (p : Play τ) : ∀ c, Small p c → (p.reads ω).length ≤ c := by
  induction p with
  | ret => exact fun _ _ => Nat.zero_le _
  | ask t a k ih => intro c h; have := ih _ _ (h.2 (ω (.call t a))); have := h.1; simp only [reads, List.length_cons]; omega
  | shw x k ih | dec x k ih =>
    intro c h; have := ih _ _ (h.2 (x.ev ω)); have := h.1; have := (x.loc (ω := ω) (ω' := ω)).1; simp only [reads, List.length_append]; omega
  | test x y k ih =>
    intro c h; have := ih _ _ (h.2 (x.ev ω = y.ev ω)); have := h.1
    have := (x.loc (ω := ω) (ω' := ω)).1; have := (y.loc (ω := ω) (ω' := ω)).1; simp only [reads, List.length_append]; omega
/-- two calls with other tags, or with other last words -/
def Tm.apart : Tm τ → Tm τ → Bool
  | .h t a, .h t' a' => t ≠ t' || match a.getLast?, a'.getLast? with | some (.w n), some (.w n') => n ≠ n' | _, _ => false
  | _, _ => false
def Fit (x : Tm τ) (v : Nat) (s : List (Tm τ × Nat)) : Prop := ∀ y ∈ s, (x = y.1 → v = y.2) ∧ (x.apart y.1 → v ≠ y.2)
/-- the output is false on every path on which a term shown twice has one value, and terms apart have two -/
def Sure : Play τ → List (Tm τ × Nat) → Prop
  | .ret b, _ => b = false | .ask _ _ k, s | .dec _ k, s => ∀ v, Sure (k v) s
  | .shw x k, s => ∀ v, Fit x v s → Sure (k v) ((x, v) :: s) | .test _ _ k, s => ∀ b, Sure (k b) s
theorem Sure.run {D : List (K τ Nat)} (inj : ∀ c ∈ D, ∀ d ∈ D, ω c = ω d → c = d) (p : Play τ) : ∀ s, Sure p s →
    (∀ y ∈ s, y.2 = y.1.ev ω ∧ y.1.pts ω ⊆ D) → p.reads ω ⊆ D → p.run ω = false := by
  induction p with
  | ret => exact fun _ h _ _ => h
  | ask t a k ih => exact fun s h g r => ih _ s (h _) g fun _ m => r (.tail _ m)
  | dec x k ih => exact fun s h g r => ih _ s (h _) g fun _ m => r (List.mem_append_right _ m)
  | test x y k ih => exact fun s h g r => ih _ s (h _) g fun _ m => r (List.mem_append_right _ (List.mem_append_right _ m))
  | shw x k ih =>
    intro s h g r
    have rx : x.pts ω ⊆ D := fun _ m => r (List.mem_append_left _ m)
    refine ih _ _ (h _ fun y m => ⟨fun e => by rw [e, (g y m).1], fun a e => ?_⟩)
      (List.forall_mem_cons.2 ⟨⟨rfl, rx⟩, g⟩) fun _ m => r (List.mem_append_right _ m)
    obtain ⟨y, u⟩ := y; obtain ⟨rfl, ry⟩ : u = y.ev ω ∧ _ := g _ m
    cases x <;> cases y <;> try cases a
    rename_i t l t' l'
    have z := K.call.inj (inj _ (rx (.head _)) _ (ry (.head _)) e)
    cases z.1
    have := congrArg List.getLast? z.2
    simp only [Tm.evs_eq, List.getLast?_map] at this
    simp only [Tm.apart, ne_eq, not_true, decide_false, Bool.false_or] at a
    split at a; swap; cases a
    rename_i h1 h2; rw [h1, h2] at this
    exact of_decide_eq_true a (Option.some.inj this)
/-- **Such a play outputs true with probability at most c² / N**, if it reads at most c points -/
theorem Sure.seldom (hN : 0 < N) {p : Play τ} {c} (h : Sure p []) (s : Small p c) : ∃ l₀, ∀ l, l₀ ⊆ l →
    Ex N l (fun ω => if p.run ω then 1 else 0) ≤ c ^ 2 / N := by
  have : IsLocallyConstant fun v : K τ Nat → Fin N => p.reads (v ·) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun v => ((Filter.eventually_all_finite (List.finite_toSet
      (p.reads (v ·)))).2 fun c _ => ((isOpen_discrete {v c}).preimage (continuous_apply c)).mem_nhds rfl).mono
        fun v' h => p.reads_loc fun c m => congrArg _ (Eq.symm (h c m))
  refine ⟨this.range_finite.toFinset.toList.flatten, fun l hl => (Ex_mono l fun ω => ?_).trans
    ((PrivacyGame.birthday (s := (p.reads ·)) (fun ω c v m => p.reads_loc fun d n => Function.update_of_ne (by rintro rfl; exact m n) ..)
      hN fun ω o c m => hl (List.mem_flatten.2 ⟨_, by simpa using ⟨fun c => ⟨ω c, o c⟩, rfl⟩, m⟩)).trans
      (div_le_div_of_nonneg_right ((Ex_mono (g := fun _ => (c : ℚ) ^ 2) l fun ω => pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.2 ((List.dedup_sublist _).length_le.trans (p.reads_len c s))) 2).trans (Ex_const hN l _).le) (by positivity)))⟩
  split; swap; · split <;> simp
  rw [if_pos]; by_contra n
  simp only [not_exists, not_and, not_or] at n
  rw [h.run (fun c a d b e => by_contra fun f => (n c a).2 d b f e) p [] nofun (.refl _)] at *; contradiction
end Hide
namespace PrivacyGame.Recursive.Run
open PrunedLedger Hide
theorem sure_old {x : T} {k s} (u) (m : (x, u) ∈ s) (h : Sure (k u) ((x, u) :: s)) : Sure (.shw x k) s :=
  fun v f => by cases (f _ m).1 rfl; exact h
theorem fit_ne {x : T} {v s} (f : Fit x v s) (y u) (m : (y, u) ∈ s) (a : x.apart y = true) : v ≠ u := (f _ m).2 a
open Lean Meta in
/-- builds a proof of Sure p s, where seen lists the members of s; the kernel checks it at the end -/
partial def sure (p s : Expr) (seen : List (Expr × Expr)) : MetaM Expr := do
  let p ← kw p; let a := p.getAppArgs; let nat := mkConst ``Nat; let tm := mkConst ``T
  let ty := mkApp2 (mkConst ``Prod [0, 0]) tm nat; let pair (x v : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) tm nat x v
  let rec mem (z l : Expr) : Nat → Expr
    | 0 => mkApp3 (mkConst ``List.Mem.head [0]) ty z l.appArg!
    | i + 1 => mkApp5 (mkConst ``List.Mem.tail [0]) ty z l.appFn!.appArg! l.appArg! (mem z l.appArg! i)
  let all (t : Name) := withLocalDeclD `v (mkConst t) fun v => do mkLambdaFVars #[v] (← sure (mkApp a.back! v) s seen)
  let goal := mkApp4 (mkConst ``Sure) (mkConst ``Tag) (mkConst ``instDecidableEqTag)
  if p.isAppOf ``Play.ret then return ← mkEqRefl (mkConst ``false)
  if let some e := p.find? fun e => e.isAppOfArity ``lands 4 && !e.hasLooseBVars then   -- the landings, written out
    let (l, h) ← spell e; let t ← inferType l; let k (x : Expr) := p.replace fun y => if y == e then x else none
    let mot ← withLocalDeclD `l t fun x => mkLambdaFVars #[x] (goal (k x) s)
    return mkApp6 (mkConst ``Eq.ndrec [0, 1]) t l mot (← sure (k l) s seen) e h
  if p.isAppOf ``Play.ask || p.isAppOf ``Play.dec then return ← all ``Nat
  if p.isAppOf ``Play.test then return ← all ``Bool
  unless p.isAppOf ``Play.shw do
    return ← viaBit p (goal · s) (sure · s seen)
  let x := a[1]!; let k := a[2]!; let more (v : Expr) := mkApp3 (mkConst ``List.cons [0]) ty (pair x v) s
  for ((y, u), i) in seen.zipIdx do
    if Kernel.isDefEqGuarded (← getEnv) (← getLCtx) x y then
      return mkAppN (mkConst ``sure_old) #[x, k, s, u, mem (pair y u) s i, ← sure (mkApp k u) (more u) ((x, u) :: seen)]
  withLocalDeclD `v nat fun v => do
    withLocalDeclD `f (mkApp5 (mkConst ``Fit) (mkConst ``Tag) (mkConst ``instDecidableEqTag) x v s) fun f => do
      let rec go : List ((Expr × Expr) × Nat) → MetaM Expr
        | [] => sure (mkApp k v) (more v) ((x, v) :: seen)
        | ((y, u), i) :: l => do
          unless (← kw (mkApp4 (mkConst ``Tm.apart) (mkConst ``Tag) (mkConst ``instDecidableEqTag) x y)).isConstOf ``true do return ← go l
          let h := mkAppN (mkConst ``fit_ne) #[x, v, s, f, y, u, mem (pair y u) s i, ← mkEqRefl (mkConst ``true)]
          withLocalDeclD `h (mkApp3 (mkConst ``Ne [1]) nat v u) fun n => do return mkApp (← mkLambdaFVars #[n] (← go l)) h
      mkLambdaFVars #[v, f] (← go seen.zipIdx)
open Lean Elab Tactic in
elab "ksure" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  (← getMainGoal).assign (← sure t.appFn!.appArg! t.appArg! [])
end PrivacyGame.Recursive.Run
