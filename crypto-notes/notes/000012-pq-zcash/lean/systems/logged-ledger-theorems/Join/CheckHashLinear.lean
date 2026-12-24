import Join.SpongeCircuits
import MainLines.Model
/-! Check is hash-linear: digests that climb from the string of a round to a cut root, column paths to tops, any
hash-linear verifier. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine.Car
variable {B K Cp : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
def cl (n k : ℕ) : Fin (n + 1) := ⟨min k n, by omega⟩
/-- Climb from x at height k, position j. -/
def rise {H : Type} (f : ℕ → H × H → H) : ℕ → H → ℕ → List H → H
  | _, x, _, [] => x
  | k, x, j, y :: ys => rise f (k + 1) (f k (kids j x y)) (j / 2) ys
theorem rise_run {H : Type} (f : ℕ → H × H → H) (d : ℕ) : ∀ k0 j (o y : ℕ → H),
    (∀ k < d, o (k + 1) = f (k0 + k) (kids (j / 2 ^ k) (o k) (y k))) → o d = rise f k0 (o 0) j ((List.range d).map y) := by
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro k0 j o y b
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, rise, ← show o 1 = f k0 (kids j (o 0) (y 0)) by simpa using b 0 (by omega)]
    refine ih _ _ (fun k => o (k + 1)) _ fun k hk => ?_
    rw [b _ (by omega), Nat.div_div_eq_div_mul, ← pow_succ', show k0 + (k + 1) = k0 + 1 + k by omega]; rfl
theorem rise_fin {H : Type} (f : ℕ → H × H → H) {n d : ℕ} (le : d ≤ n) {j} {o : Fin (n + 1) → H} {y : ℕ → H}
    (b : ∀ k : Fin n, o k.succ = f k (kids (j / 2 ^ (k : ℕ)) (o k.castSucc) (y k))) :
    o (cl n d) = rise f 0 (o 0) j ((List.range d).map y) :=
  (rise_run f d 0 j (fun k => o (cl n k)) y fun k hk => by
    have := b ⟨k, by omega⟩
    simp only [cl, zero_add, min_eq_left (show k + 1 ≤ n by omega), min_eq_left (show k ≤ n by omega)]
    exact this).trans (by simp [cl])
theorem climb_rise {Str H : Type} (h : Str → H) (nd : ℕ → H × H → Str) (ys : List H) :
    ∀ k x j, CompiledLine.climbH h nd k x j ys = rise (fun k z => h (nd k z)) k x j ys := by
  induction ys with
  | nil => intros; rfl
  | cons y ys ih => intro k s j; exact ih _ _ _
abbrev sub {V V' : Type} (f : V → V' ⊕ B) (l : List (V ⊕ B)) := l.map (Sum.elim f .inr)
theorem mem_sub {V V' : Type} {f : V → V' ⊕ B} {l : List (V ⊕ B)} {v} : .inl v ∈ sub f l ↔ ∃ x, .inl x ∈ l ∧ f x = .inl v := by
  simp [sub]

variable (S : CompiledLine.Sys) (Z : Sponge B K Cp)
/-- Tokens over data X and two hashes, and the call that they spell. -/
abbrev Tw (X : Type) := List ((X ⊕ Bool × Fin Z.σ) ⊕ B)
abbrev Hv := Fin Z.σ → B
def Sponge.call {X : Type} (t : Tw Z X) (d : X → B) (x : Hv Z × Hv Z) : Hv Z :=
  Z.H (spell (Sum.elim d fun z => cond z.1 x.2 x.1 z.2) t)
/-- A chain of calls: call i reads data, the call before it (0 at the start) and the hash e i. -/
def Sponge.fold {X : Type} (t : ℕ → Tw Z X) (d : X → B) (e : ℕ → Hv Z) : ℕ → Hv Z
  | 0 => 0
  | i+1 => Z.call (t i) d (fold t d e i, e i)
/-- h is the sponge; a hash is whole symbols; a node of a column tree spells both children and constants. -/
structure Bytes where
  str : S.Str → List B
  hsh : S.Hash ≃ Hv Z
  h_eq : ∀ s, hsh (S.h s) = Z.H (str s)
  tc : S.Ty → ℕ → Tw Z Empty
  tc_eq : ∀ id k x, str (S.encNode id k x) = spell (Sum.elim Empty.elim fun z => cond z.1 (hsh x.2) (hsh x.1) z.2) (tc id k)
  tc_all : ∀ id k z, .inl (.inr z) ∈ tc id k
variable {S Z} (Y : Bytes S Z) (id : S.Ty)
/-- The layout of a body of type id. Messages lie on symbols X, salt and column on symbols XC, opened columns are Q.
Round i makes nP i inner calls tp, then the call tb on the round before and the last inner call, then dep r i ≤ cap i
calls tn along the place pos r i. Constants may come from the record; lengths do not. -/
structure Lay where
  (X XC Q : Type)
  [fX : Fintype X] [fC : Fintype XC] [fQ : Fintype Q] [nQ : Nonempty Q]
  (nP cap lb : ℕ → ℕ)
  (lp ln : ℕ → ℕ → ℕ)
  tb : S.Rec → ℕ → Tw Z X
  (tp tn : S.Rec → ℕ → ℕ → Tw Z X)
  len_eq : ∀ r i k, (tb r i).length = lb i ∧ (tp r i k).length = lp i k ∧ (tn r i k).length = ln i k
  all : ∀ r x, ∃ i ≤ S.last id, .inl (.inl x) ∈ tb r i ∨ (∃ k < nP i, .inl (.inl x) ∈ tp r i k) ∨
    ∃ k < cap i, .inl (.inl x) ∈ tn r i k
  tn_all : ∀ r i k z, .inl (.inr z) ∈ tn r i k
  /-- the native tests of digests; depth, position and the σ' symbols of the cut root -/
  Range : S.Rec → Prop
  (dep pos : S.Rec → ℕ → ℕ)
  dep_le : ∀ r i, Range r → i ≤ S.last id → dep r i ≤ cap i
  σ' : ℕ
  ci : Fin σ' → Fin Z.σ
  cs : S.Rec → ℕ → Fin σ' → B
  port : S.Rec → (X → B) → S.Port
  root : S.Rec → (X → B) → List (Hv Z) → S.Root
  msg : S.Rec → (X → B) → ℕ → List (Hv Z) → S.Msg
  D_eq : ∀ r d (ys : ℕ → List (Hv Z)) (b : S.Body), r.id = id → Range r → (∀ i, (ys i).length = dep r i) → b.y = port r d →
    b.rt = root r d (ys 0) → (∀ i, b.m i = msg r d i (ys i)) → ∀ i ≤ S.last id, ((r.st i).d = S.D id i (b.τ i) ↔
      rise (fun k => Z.call (tn r i k) d) 0 (Z.fold (tb r) d (fun i => Z.fold (tp r i) d 0 (nP i)) (i + 1)) (pos r i) (ys i) ∘ ci =
        cs r i)
  leaf : (XC → B) → S.Salt × S.Sym
  tl : List (XC ⊕ B)
  leaf_eq : ∀ d, Y.str (S.encLeaf id (leaf d)) = spell d tl
  all' : ∀ x, .inl x ∈ tl
  en : S.Rec → Q → ℕ
  en_inj : ∀ r, r.id = id → Function.Injective (en r)
  en_pos : ∀ r p, r.id = id → (p ∈ S.rpos r ↔ ∃ q, en r q = p)
  top : ℕ → Fin Z.σ → X
  top_eq : ∀ r d ys q, r.id = id → Range r → ys.length = dep r 0 → Y.hsh (S.cap id (root r d ys) (en r q)) = d ∘ top (en r q)
attribute [instance] Lay.fX Lay.fC Lay.fQ Lay.nQ

namespace Lay
variable {Y id} (L : Lay Y id)
/-- The body b is spelled by the symbols u and the siblings ys. -/
structure Shows (r : S.Rec) (u : L.X ⊕ L.Q × L.XC → B) (ys : ℕ → List (Hv Z)) (b : S.Body) : Prop where
  len : ∀ i ≤ S.last id, (ys i).length = L.dep r i
  y : b.y = L.port r (u ∘ .inl)
  rt : b.rt = L.root r (u ∘ .inl) (ys 0)
  m : ∀ i < S.last id, b.m (i + 1) = L.msg r (u ∘ .inl) (i + 1) (ys (i + 1))
  col : ∀ q, (b.salt (L.en r q), b.col (L.en r q)) = L.leaf fun x => u (.inr (q, x))
/-- b' equals b wherever Check reads: ports, root, messages, and the opened columns with their salts and paths. -/
def _root_.LoggedLedger.Agree (r : S.Rec) (b' b : S.Body) : Prop := b'.y = b.y ∧ b'.rt = b.rt ∧ (∀ i ≤ S.last r.id, b'.τ i = b.τ i) ∧
  ∀ p ∈ S.rpos r, (b'.salt p, b'.col p) = (b.salt p, b.col p) ∧ b'.path p = b.path p
abbrev Rd (_ : Lay Y id) := Fin (S.last id + 1)
abbrev Sg := (Σ i : L.Rd, Fin (L.nP i)) ⊕ (Σ i : L.Rd, Fin (L.cap i + 1)) ⊕ L.Q × Fin (S.depth id + 1)
abbrev Sb := (Σ i : L.Rd, Fin (L.cap i)) ⊕ L.Q × Fin (S.depth id)
abbrev Xs := (L.X ⊕ L.Q × L.XC) ⊕ L.Sb × Fin Z.σ
abbrev Tk := (L.Xs ⊕ L.Sg × Fin Z.σ) ⊕ B
def dat (x : L.X) : L.Tk := .inl (.inl (.inl (.inl x)))
def out (g : L.Sg) (o : Fin Z.σ) : L.Tk := .inl (.inr (g, o))
def opt (g : Option L.Sg) (o : Fin Z.σ) : L.Tk := g.elim (.inr 0) (L.out · o)
def two (g g' : Option L.Sg) : L.X ⊕ Bool × Fin Z.σ → L.Tk := Sum.elim L.dat fun z => L.opt (cond z.1 g' g) z.2
/-- The inner call before number k; the round before. -/
def pre (i : L.Rd) : ℕ → Option L.Sg
  | 0 => none
  | k+1 => if h : k < L.nP i then some (.inl ⟨i, k, h⟩) else none
def bef (i : L.Rd) : Option L.Sg := Fin.cases none (fun i => some (.inr (.inl ⟨i.castSucc, 0⟩))) i
/-- A path step: the hash below goes left or right as the position in the record says. -/
def step (j : ℕ) (g : L.Sg) (s : L.Sb) (z : Bool × Fin Z.σ) : L.Tk :=
  if z.1 = decide (j % 2 = 1) then L.out g z.2 else .inl (.inl (.inr (s, z.2)))
def tok (r : S.Rec) : L.Sg → List L.Tk
  | .inl ⟨i, k⟩ => sub (L.two (L.pre i k) none) (L.tp r i k)
  | .inr (.inl ⟨i, k⟩) => Fin.cases (sub (L.two (L.bef i) (L.pre i (L.nP i))) (L.tb r i)) (fun k => sub (Sum.elim L.dat
      (L.step (L.pos r i / 2 ^ (k : ℕ)) (.inr (.inl ⟨i, k.castSucc⟩)) (.inl ⟨i, k⟩))) (L.tn r i k)) k
  | .inr (.inr (q, k)) => Fin.cases (sub (fun x => .inl (.inl (.inl (.inr (q, x))))) L.tl) (fun k => sub (Sum.elim Empty.elim
      (L.step (L.en r q / 2 ^ (k : ℕ)) (.inr (.inr (q, k.castSucc))) (.inr (q, k)))) (Y.tc id k)) k
def len : L.Sg → ℕ
  | .inl ⟨i, k⟩ => L.lp i k
  | .inr (.inl ⟨i, k⟩) => Fin.cases (L.lb i) (fun k => L.ln i k) k
  | .inr (.inr (_, k)) => Fin.cases L.tl.length (fun k => (Y.tc id k).length) k
def rk : L.Sg → ℕ
  | .inl ⟨_, k⟩ => k
  | .inr (.inl ⟨i, k⟩) => (univ.sup fun i : L.Rd => L.nP i) + i + k
  | .inr (.inr (_, k)) => k
def sib {n : ℕ} (d : L.Xs → B) (s : Fin n → L.Sb) (k : ℕ) : Hv Z := fun o => if h : k < n then d (.inr (s ⟨k, h⟩, o)) else 0
def sibs (r : S.Rec) (d : L.Xs → B) (i : ℕ) : List (Hv Z) := (List.range (L.dep r i)).map (L.sib d fun k => .inl ⟨cl _ i, k⟩)
noncomputable def body (r : S.Rec) (d : L.Xs → B) : S.Body :=
  let d0 := d ∘ .inl ∘ .inl
  let q := Function.invFun (L.en r)
  ⟨L.port r d0, L.root r d0 (L.sibs r d 0), fun i => L.msg r d0 i (L.sibs r d i),
    fun p => (L.leaf fun x => d (.inl (.inr (q p, x)))).2, fun p => (L.leaf fun x => d (.inl (.inr (q p, x)))).1,
    fun p => ((List.range (S.depth id)).map (L.sib d fun k => .inr (q p, k))).map Y.hsh.symm⟩
theorem shows {r} (e : r.id = id) (d) : L.Shows r (d ∘ .inl) (L.sibs r d) (L.body r d) :=
  ⟨by simp [sibs], rfl, rfl, fun _ _ => rfl, fun q => by
    simp only [body, Function.leftInverse_invFun (L.en_inj r e) q]; rfl⟩

section run
variable {L} {r : S.Rec} {u : L.Xs ⊕ L.Sg × Fin Z.σ → B} (ru : ∀ g o, u (.inr (g, o)) = Z.H (spell u (L.tok r g)) o)
def O (u : L.Xs ⊕ L.Sg × Fin Z.σ → B) (g : L.Sg) : Hv Z := fun o => u (.inr (g, o))
include ru
theorem O_step {X g g' j n s} {k : Fin n} {t : Tw Z X} {f d} (e : L.tok r g = sub (Sum.elim f (L.step j g' (s k))) t)
    (hf : ∀ x, (f x).elim u _root_.id = d x) : O u g = Z.call t d (kids j (O u g') (L.sib (u ∘ .inl) s k)) := funext fun o => by
  rw [O, ru, e, spell_map, Sponge.call]
  congr 2; funext x
  rcases x with x | ⟨b, o⟩
  · exact hf x
  rcases Nat.mod_two_eq_zero_or_one j with c | c <;> cases b <;> simp [step, kids, c, O, sib, out]
theorem O_two {g a a' t} (e : L.tok r g = sub (L.two a a') t) :
    O u g = Z.call t (u ∘ .inl ∘ .inl ∘ .inl) (a.elim 0 (O u), a'.elim 0 (O u)) := funext fun o => by
  rw [O, ru, e, spell_map, Sponge.call]
  congr 2; funext x
  rcases x with x | ⟨_ | _, o⟩
  exacts [rfl, by cases a <;> rfl, by cases a' <;> rfl]
theorem O_pre (i : L.Rd) (k) (h : k ≤ L.nP i) : (L.pre i k).elim 0 (O u) = Z.fold (L.tp r i) (u ∘ .inl ∘ .inl ∘ .inl) 0 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pre, dif_pos (show k < _ from h), Option.elim_some, O_two ru rfl, ih (by omega)]; rfl
theorem O_base (i : L.Rd) : O u (.inr (.inl ⟨i, 0⟩)) = Z.fold (L.tb r) (u ∘ .inl ∘ .inl ∘ .inl)
    (fun i => Z.fold (L.tp r i) (u ∘ .inl ∘ .inl ∘ .inl) 0 (L.nP i)) (i + 1) := by
  induction i using Fin.induction with
  | zero => rw [O_two ru rfl, O_pre ru _ _ le_rfl]; rfl
  | succ i ih => rw [O_two ru rfl, O_pre ru _ _ le_rfl, bef, Fin.cases_succ, Option.elim_some, ih]; rfl
theorem digest (e : r.id = id) (g : L.Range r) (i : L.Rd) : (r.st i).d = S.D id i ((L.body r (u ∘ .inl)).τ i) ↔
    ∀ o, u (.inr (.inr (.inl ⟨i, cl _ (L.dep r i)⟩), L.ci o)) = L.cs r i o := by
  have le := Nat.lt_succ_iff.mp i.2
  have t := rise_fin (fun k => Z.call (L.tn r i k) (u ∘ .inl ∘ .inl ∘ .inl)) (L.dep_le r i g le)
    (o := fun k => O u (.inr (.inl ⟨i, k⟩))) fun k => O_step ru (s := fun k => .inl ⟨i, k⟩) (k := k) rfl fun _ => rfl
  have ci : ∀ j : L.Rd, j = i → (L.sib (u ∘ .inl) fun k => .inl ⟨j, k⟩) = L.sib (u ∘ .inl) fun k => .inl ⟨i, k⟩ := by
    rintro _ rfl; rfl
  rw [L.D_eq r (u ∘ .inl ∘ .inl ∘ .inl) (L.sibs r (u ∘ .inl)) _ e g (by simp [sibs]) rfl rfl (fun _ => rfl) i le, ← O_base ru, sibs,
    ci _ (Fin.ext (min_eq_left le)), ← t, funext_iff]
  rfl
theorem column (e : r.id = id) (g : L.Range r) (q) : let b := L.body r (u ∘ .inl); let p := L.en r q
    CompiledLine.climbH S.h (S.encNode id) 0 (S.h (S.encLeaf id (b.salt p, b.col p))) p (b.path p) = S.cap id b.rt p ↔
    ∀ o, u (.inr (.inr (.inr (q, Fin.last _)), o)) = u (.inl (.inl (.inl (L.top p o)))) := by
  intro b p
  have t := rise_fin (fun k z => S.h (S.encNode id k z)) le_rfl (j := p) (o := fun k => Y.hsh.symm (O u (.inr (.inr (q, k)))))
    (y := fun k => Y.hsh.symm (L.sib (u ∘ .inl) (fun k => .inr (q, k)) k)) fun k => Y.hsh.symm_apply_eq.mpr (by
      rw [O_step ru (s := fun k => .inr (q, k)) (k := k) (d := Empty.elim) rfl (fun x => x.elim), Y.h_eq, Y.tc_eq, Sponge.call]
      unfold kids; split_ifs <;> simp only [Equiv.apply_symm_apply])
  have z : Y.hsh.symm (O u (.inr (.inr (q, 0)))) = S.h (S.encLeaf id (L.leaf fun x => u (.inl (.inl (.inr (q, x)))))) :=
    Y.hsh.symm_apply_eq.mpr (funext fun o => by rw [O, ru, Y.h_eq, L.leaf_eq]; exact congrArg (Z.H · o) (spell_map _ _ _))
  rw [← climb_rise S.h (S.encNode id), show cl _ _ = Fin.last (S.depth id) from Fin.ext (min_self _), z] at t
  have c : Y.hsh (S.cap id b.rt p) = _ := L.top_eq r _ _ q e g (by simp [sibs])
  rw [← Y.hsh.injective.eq_iff, c, funext_iff]
  simp only [b, p, body, Function.leftInverse_invFun (L.en_inj r e) q, Function.comp_def, List.map_map] at t ⊢
  simp only [← t, O, Equiv.apply_symm_apply]
end run

variable {Gk Gm : Type} [Fintype Gm] (ga : Gm → (Gk → K) → K)
/-- The verifier of type id is hash-linear on the symbols of its layout. -/
structure Ver where
  A : S.Rec → (L.X ⊕ L.Q × L.XC → B) → Prop
  t : HLin ga A
  acc : ∀ r u ys b, r.id = id → L.Range r → L.Shows r u ys b → (A r u ↔ S.Accepts r b b.col)
variable {L ga} (V : L.Ver ga)
/-- Check of type id is hash-linear, if its verifier is. -/
noncomputable def Ver.hl : HL ga Z (fun r : S.Rec => r.id = id) fun r b => L.Range r ∧ S.Check r b where
  Sg := L.Sg
  X := L.Xs
  len := L.len
  tok := L.tok
  len_eq r := by
    rintro (⟨i, k⟩ | ⟨i, k⟩ | ⟨q, k⟩)
    · simp [tok, len, L.len_eq]
    all_goals induction k using Fin.cases <;> simp [tok, len, L.len_eq, (L.len_eq r _ 0).1]
  cover r := by
    have st : ∀ {X} f j g s o (t : Tw Z X), (∀ z, .inl (.inr z) ∈ t) → .inl (.inl (.inr (s, o))) ∈ sub (Sum.elim f (L.step j g s)) t :=
      fun f j g s o t h => mem_sub.mpr ⟨_, h (!decide (j % 2 = 1), o), by simp [step]⟩
    rintro ((x | ⟨q, x⟩) | ⟨⟨i, k⟩ | ⟨q, k⟩, o⟩)
    · obtain ⟨i, l, m | ⟨k, n, m⟩ | ⟨k, n, m⟩⟩ := L.all r x
      · exact ⟨.inr (.inl ⟨⟨i, by omega⟩, 0⟩), by simp only [tok, Fin.cases_zero]; exact mem_sub.mpr ⟨_, m, rfl⟩⟩
      · exact ⟨.inl ⟨⟨i, by omega⟩, k, n⟩, (mem_sub (f := L.two _ _)).mpr ⟨_, m, rfl⟩⟩
      · exact ⟨.inr (.inl ⟨⟨i, by omega⟩, Fin.succ ⟨k, n⟩⟩), (mem_sub (f := Sum.elim L.dat _)).mpr ⟨_, m, rfl⟩⟩
    exacts [⟨.inr (.inr (q, 0)), mem_sub.mpr ⟨_, L.all' x, rfl⟩⟩, ⟨.inr (.inl ⟨i, k.succ⟩), st _ _ _ _ _ _ (L.tn_all _ _ _)⟩,
      ⟨.inr (.inr (q, k.succ)), st _ _ _ _ _ _ (Y.tc_all _ _)⟩]
  rk := L.rk
  down r := by
    have st : ∀ j g s z g' o, L.step j g s z = .inl (.inr (g', o)) → g' = g := fun j g s z g' o e => by
      unfold step out at e; split_ifs at e <;> simp_all
    have tw : ∀ a a' t g' o, .inl (.inr (g', o)) ∈ sub (L.two a a') t → a = some g' ∨ a' = some g' := fun a a' t g' o m => by
      obtain ⟨x | ⟨_ | _, x⟩, -, e⟩ := mem_sub.mp m
      · cases e
      · cases a <;> cases e
        exact .inl rfl
      · cases a' <;> cases e
        exact .inr rfl
    have pr : ∀ i k g', L.pre i k = some g' → L.rk g' < k := by
      rintro i (_ | k) g' e
      · cases e
      · rw [pre] at e; split_ifs at e; cases e; simp [rk]
    rintro (⟨i, k⟩ | ⟨i, k⟩ | ⟨q, k⟩) g' o m
    · exact (tw _ _ _ _ _ m).elim (pr _ _ _) (by simp)
    · induction k using Fin.cases with
      | succ k => obtain ⟨x | x, -, e⟩ := mem_sub.mp m; cases e; rw [st _ _ _ _ _ _ e]; simp [rk]
      | zero =>
        rcases tw _ _ _ _ _ m with e | e
        · induction i using Fin.cases <;> cases e
          simp [rk]
        · exact (pr _ _ _ e).trans_le ((le_sup (f := fun i : L.Rd => L.nP i) (mem_univ i)).trans (by simp [rk]))
    · induction k using Fin.cases with
      | succ k => obtain ⟨x | x, -, e⟩ := mem_sub.mp m; cases x; rw [st _ _ _ _ _ _ e]; simp [rk]
      | zero => obtain ⟨x, -, e⟩ := mem_sub.mp m; cases e
  P := _
  t := (HLin.pure ga L.Range).and ((HLin.ties ga
    (fun r (z : L.Rd × Fin L.σ') => .inr (.inr (.inl ⟨z.1, cl _ (L.dep r z.1)⟩), L.ci z.2))
    fun r z => .inr (L.cs r z.1 z.2)).and ((HLin.ties ga
    (fun _ (z : L.Q × Fin Z.σ) => .inr (.inr (.inr (z.1, Fin.last _)), z.2)) fun r z => L.dat (L.top (L.en r z.1) z.2)).and
    (V.t.comap (fun r => r) fun _ => .inl ∘ .inl)))
  body := L.body
  iff r u e ru := and_congr_right fun g => by
    subst e
    refine and_congr ?_ (and_congr ?_ (V.acc r _ _ _ rfl g (L.shows rfl (u ∘ .inl))))
    · exact ⟨fun h i hi => (digest ru rfl g ⟨i, by omega⟩).mpr fun o => h (_, o),
        fun h z => (digest ru rfl g z.1).mp (h _ (Nat.lt_succ_iff.mp z.1.2)) z.2⟩
    · refine ⟨fun h p hp => ?_, fun h z => (column ru rfl g z.1).mp (h _ ((L.en_pos r _ rfl).mpr ⟨_, rfl⟩)).2 z.2⟩
      obtain ⟨q, rfl⟩ := (L.en_pos r p rfl).mp hp
      exact ⟨by simp [body], (column ru rfl g q).mpr fun o => h (q, o)⟩
include V in
/-- Every body in format that passes Check agrees, wherever Check reads, with a body spelled by data that passes Check. -/
theorem Ver.spells {r b u ys} (e : r.id = id) (g : L.Range r) (sh : L.Shows r u ys b) (c : S.Check r b) :
    ∃ d, S.Check r (L.body r d) ∧ Agree r (L.body r d) b := by
  subst e
  let d : L.Xs → B := Sum.elim u fun z => z.1.elim (fun x => (ys x.1).getD x.2 0)
    (fun x => ((b.path (L.en r x.1)).map Y.hsh).getD x.2 0) z.2
  have sb : ∀ {n} (s : Fin n → L.Sb) (l : List (Hv Z)), l.length ≤ n →
      (∀ k o, d (.inr (s k, o)) = l.getD k 0 o) → (List.range l.length).map (L.sib d s) = l :=
    fun s l le h => List.ext_getElem (by simp) fun k _ hk => funext fun o => by
      simp only [List.getElem_map, List.getElem_range, sib, dif_pos (hk.trans_le le), h, List.getD_eq_getElem _ _ hk]
  have hp : ∀ i ≤ S.last r.id, L.sibs r d i = ys i := fun i hi => by
    rw [sibs, ← sh.len i hi]
    exact sb _ _ (by simpa only [cl, min_eq_left hi, sh.len i hi] using L.dep_le r i g hi) fun k o => by
      simp only [d, Sum.elim_inr, Sum.elim_inl, cl, min_eq_left hi]
  have rt : (L.body r d).rt = b.rt := by rw [sh.rt, ← hp 0 (Nat.zero_le _)]; rfl
  have τ : ∀ i ≤ S.last r.id, (L.body r d).τ i = b.τ i := fun i => by
    induction i with
    | zero => exact fun _ => congrArg₂ CompiledLine.Tau.first sh.y.symm rt
    | succ i ih => exact fun hi => congrArg₂ CompiledLine.Tau.next (ih (by omega)) (by rw [sh.m i hi, ← hp _ hi]; rfl)
  have cl : ∀ p ∈ S.rpos r, ((L.body r d).salt p, (L.body r d).col p) = (b.salt p, b.col p) ∧ (L.body r d).path p = b.path p := fun p m => by
    have a1 := (c.2.1 p m).1
    obtain ⟨q, rfl⟩ := (L.en_pos r p rfl).mp m
    have := sb (fun k => .inr (q, k)) ((b.path (L.en r q)).map Y.hsh) (by simpa using a1.le) fun _ _ => rfl
    rw [List.length_map, a1] at this
    rw [sh.col]
    simp only [body, Function.leftInverse_invFun (L.en_inj r rfl) q, this]
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id, and_true]
    rfl
  exact ⟨d, ⟨fun i hi => τ i hi ▸ c.1 i hi, fun p m => by rw [rt, (cl p m).1, (cl p m).2]; exact c.2.1 p m,
    (V.acc r u _ _ rfl g (L.shows rfl d)).mp ((V.acc r u _ b rfl g sh).mpr c.2.2)⟩, sh.y.symm, rt, τ, cl⟩
include V in
theorem Ver.onto {r b u ys} (e : r.id = id) (g : L.Range r) (sh : L.Shows r u ys b) (c : S.Check r b) :
    ∃ d, S.Check r (L.body r d) ∧ (L.body r d).y = b.y := (V.spells e g sh c).imp fun _ => .imp_right And.left
end Lay
end LoggedLedger
