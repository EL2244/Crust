import Join.JointBinding
/-! The digest format. The string of a round is hashed uncut and climbs a path; the last call is cut. Depth and place are shown
in the digest (nodes under shared roots) or fixed by type and group (sheaves, approvals). The first string holds key, nx,
outer ports and a word over inner ports and tops. A call on the path may hold a nonce. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
section
variable {Str Hash Cut A Nu : Type} (h : Str → Hash) (cut : Hash → Cut) (nd : ℕ → (Hash × Hash) × Nu → Str)
/-- On inputs in p, f binds its input, or two of the listed strings collide on the cut. -/
def Bd {B : Type} (p : A → Prop) (f : A → B) (c : A → List Str) : Prop :=
  ∀ a a', p a → p a' → f a = f a' → NoColl (fun s => cut (h s)) (c a ++ c a') → a = a'
theorem bd_inj {B : Type} {p} {f : A → B} (hf : ∀ a a', p a → p a' → f a = f a' → a = a') : Bd h cut p f fun _ => [] :=
  fun _ _ x y z _ => hf _ _ x y z
/-- The string hashed last on the path from s at height k, position j; the strings hashed on the way. -/
def top : ℕ → Str → ℕ → List (Hash × Nu) → Str
  | _, s, _, [] => s
  | k, s, j, y :: ys => top (k+1) (nd k (kids j (h s) y.1, y.2)) (j / 2) ys
def way : ℕ → Str → ℕ → List (Hash × Nu) → List Str
  | _, s, _, [] => [s]
  | k, s, j, y :: ys => s :: way (k+1) (nd k (kids j (h s) y.1, y.2)) (j / 2) ys
theorem path_binds (hn : ∀ k, Function.Injective (nd k)) {C : List Str} (nc : NoColl (fun s => cut (h s)) C)
    (ys : List (Hash × Nu)) : ∀ ys' k s s' j, ys.length = ys'.length → way h nd k s j ys ⊆ C → way h nd k s' j ys' ⊆ C →
      cut (h (top h nd k s j ys)) = cut (h (top h nd k s' j ys')) → s = s' ∧ ys = ys' := by
  induction ys with
  | nil => rintro (_ | _) k s s' j l a b e; exacts [⟨nc _ (a (by simp [way])) _ (b (by simp [way])) e, rfl⟩, by simp at l]
  | cons y ys ih =>
    rintro (_ | ⟨y', ys'⟩) k s s' j l a b e
    · simp at l
    obtain ⟨e1, rfl⟩ := ih ys' _ _ _ _ (by simpa using l) (List.subset_of_cons_subset a) (List.subset_of_cons_subset b) e
    obtain ⟨e2, e4⟩ := Prod.mk.inj (hn _ e1)
    have e3 : h s = h s' ∧ y.1 = y'.1 := by unfold kids at e2; split_ifs at e2 <;> simp_all
    exact ⟨nc _ (a List.mem_cons_self) _ (b List.mem_cons_self) (congrArg cut e3.1), by rw [Prod.ext e3.2 e4]⟩
end

/-- How the digests of S are made. A place is a position and a list of siblings, each with a nonce field. -/
structure Fmt (S : Sys) where
  (Cut Kd Out Inn Key Core Rw Text Mw Nu : Type)
  [fin : Fintype Kd]
  cls : S.Ty → Kd
  cut : Kd → S.Hash → Cut
  nd : S.Ty → ℕ → ℕ → (S.Hash × S.Hash) × Nu → S.Str
  nd_inj : ∀ id i k, Function.Injective (nd id i k)
  /-- ports are (outer, inner, group); rt is (key with nx, tops, place); a message is (text, place) -/
  pt : S.Port → Out × Inn × Option S.Sl
  pt_inj : Function.Injective pt
  rt : S.Root → Key × Core × ℕ × List (S.Hash × Nu)
  rt_inj : Function.Injective rt
  msg : S.Msg → Text × ℕ × List (S.Hash × Nu)
  msg_inj : Function.Injective msg
  /-- lengths, by type -/
  f0 : S.Ty → Key × Out × Rw → Prop
  fR : S.Ty → Inn × Core → Prop
  fM : S.Ty → ℕ → Text → Prop
  /-- the word over inner ports and tops, and over a text: a call (bd_call) or the data (bd_inj) -/
  R : S.Ty → Inn × Core → Rw
  Rc : S.Ty → Inn × Core → List S.Str
  R_bd : ∀ id, Bd S.h (cut (cls id)) (fR id) (R id) (Rc id)
  Mh : S.Ty → ℕ → Text → Mw
  Mc : S.Ty → ℕ → Text → List S.Str
  M_bd : ∀ id i, Bd S.h (cut (cls id)) (fM id i) (Mh id i) (Mc id i)
  e0 : S.Ty → Option S.Sl → Key × Out × Rw → S.Str
  e0_inj : ∀ id c x x', f0 id x → f0 id x' → e0 id c x = e0 id c x' → x = x'
  /-- the string of a later round may read all that came before -/
  e1 : S.Ty → S.T → Mw → S.Str
  e1_inj : ∀ id τ τ' m m', round τ = round τ' → e1 id τ m = e1 id τ' m' → m = m'
  /-- what digest, type and group show: the cut root, the depth, the position -/
  dig : S.Ty → Option S.Sl → S.Dig → Cut × ℕ × ℕ
namespace Fmt
variable {S : Sys} (F : Fmt S)
abbrev Place := ℕ × List (S.Hash × F.Nu)
def at' (id : S.Ty) (i : ℕ) (s : S.Str) (p : F.Place) : F.Cut × ℕ × ℕ :=
  (F.cut (F.cls id) (S.h (top S.h (F.nd id i) 0 s p.1 p.2)), p.2.length, p.1)
/-- A head: group, key, outer ports, the word R over inner ports and tops, place. -/
abbrev Head := Option S.Sl × (F.Key × F.Out × F.Rw) × F.Place
def hd (id : S.Ty) (y : S.Port) (r : S.Root) : F.Head :=
  ((F.pt y).2.2, ((F.rt r).1, (F.pt y).1, F.R id ((F.pt y).2.1, (F.rt r).2.1)), (F.rt r).2.2)
def hcalls (id : S.Ty) (η : F.Head) : List S.Str := way S.h (F.nd id 0) 0 (F.e0 id η.1 η.2.1) η.2.2.1 η.2.2.2
def Opens (id : S.Ty) (c : Option S.Sl) (η : F.Head) (d : S.Dig) : Prop :=
  η.1 = c ∧ F.f0 id η.2.1 ∧ F.dig id c d = F.at' id 0 (F.e0 id η.1 η.2.1) η.2.2
def calls (id : S.Ty) : S.T → List S.Str
  | .first y r => F.hcalls id (F.hd id y r) ++ F.Rc id ((F.pt y).2.1, (F.rt r).2.1)
  | .next τ m => way S.h (F.nd id (round τ + 1)) 0 (F.e1 id τ (F.Mh id (round τ) (F.msg m).1)) (F.msg m).2.1 (F.msg m).2.2 ++
      F.Mc id (round τ) (F.msg m).1
/-- τ has the lengths of its type, and S.D gives the digest of this format. -/
def fit (id : S.Ty) (c : Option S.Sl) : S.T → Prop
  | .first y r => F.Opens id c (F.hd id y r) (S.D id 0 (.first y r)) ∧ F.fR id ((F.pt y).2.1, (F.rt r).2.1)
  | .next τ m => F.fM id (round τ) (F.msg m).1 ∧ F.dig id c (S.D id (round τ + 1) (.next τ m)) =
      F.at' id (round τ + 1) (F.e1 id τ (F.Mh id (round τ) (F.msg m).1)) (F.msg m).2
/-- Check tests this format. -/
def Is : Prop := ∀ r b, S.Check r b → ∀ i ≤ S.last r.id, F.fit r.id (grp r) (b.τ i)

theorem at_binds {C id i s s'} {p p' : F.Place} (nc : NoColl (fun s => F.cut (F.cls id) (S.h s)) C)
    (a : way S.h (F.nd id i) 0 s p.1 p.2 ⊆ C) (b : way S.h (F.nd id i) 0 s' p'.1 p'.2 ⊆ C)
    (e : F.at' id i s p = F.at' id i s' p') : s = s' ∧ p = p' := by
  obtain ⟨j, ys⟩ := p
  obtain ⟨j', ys'⟩ := p'
  simp only [at', Prod.mk.injEq] at e
  obtain ⟨e, l, rfl⟩ := e
  simpa using path_binds S.h _ _ (F.nd_inj id i) nc ys ys' 0 s s' j l a b e
theorem head_binds {C id c d} {η η' : F.Head} (nc : NoColl (fun s => F.cut (F.cls id) (S.h s)) C) (a : F.hcalls id η ⊆ C)
    (b : F.hcalls id η' ⊆ C) (o : F.Opens id c η d) (o' : F.Opens id c η' d) : η = η' := by
  obtain ⟨e1, e2⟩ := F.at_binds nc a b (o.2.2.symm.trans o'.2.2)
  rw [o.1, o'.1] at e1
  exact Prod.ext (o.1.trans o'.1.symm) (Prod.ext (F.e0_inj id _ _ _ o.2.1 o'.2.1 e1) e2)
/-- The format binds, and heads show the outer ports. g k is h under the cut of class k. -/
def heads (is : F.Is) : Heads S where
  Cut := F.Cut
  Kd := F.Kd
  fin := F.fin
  cls := F.cls
  g k s := F.cut k (S.h s)
  calls := F.calls
  fit := F.fit
  fit_of := is
  bind id c τ τ' f f' r e nc := by
    rcases τ with ⟨y, t⟩ | ⟨τ, m⟩ <;> rcases τ' with ⟨y', t'⟩ | ⟨τ', m'⟩ <;> simp only [round] at r e <;> try omega
    · have x := F.head_binds nc (by simp only [calls]; grind) (by simp only [calls]; grind) (e ▸ f.1) f'.1
      simp only [hd, Prod.mk.injEq] at x
      have z := Prod.mk.inj (F.R_bd id _ _ f.2 f'.2 x.2.1.2.2 (nc_sub nc (by simp only [calls]; grind)))
      rw [F.pt_inj (Prod.ext x.2.1.2.1 (Prod.ext z.1 x.1)), F.rt_inj (Prod.ext x.2.1.1 (Prod.ext z.2 x.2.2))]
    · have r : round τ = round τ' := by omega
      simp only [fit, calls, ← r] at f f' nc
      obtain ⟨x1, x2⟩ := F.at_binds nc (by grind) (by grind) (f.2.symm.trans (e ▸ f'.2))
      exact congrArg Sum.inr (F.msg_inj (Prod.ext (F.M_bd id _ _ _ f.1 f'.1 (F.e1_inj _ _ _ _ _ r x1) (nc_sub nc (by grind))) x2))
  Head := F.Head
  Out := F.Out
  out y := (F.pt y).1
  port η := η.2.1.2.1
  Opens := F.Opens
  hcalls := F.hcalls
  head id c η y r f o nc := congrArg (·.2.1.2.1) (F.head_binds (η' := F.hd id y r) nc (List.subset_append_left _ _)
    (by simp only [calls]; grind) o f.1)
/-- The head of a body that passes Check opens its first digest. -/
theorem honest_head (is : F.Is) {r b} (c : S.Check r b) : F.Opens r.id (grp r) (F.hd r.id b.y b.rt) (r.st 0).d :=
  c.1 0 (Nat.zero_le _) ▸ (is r b c 0 (Nat.zero_le _)).1
end Fmt
end LoggedLedger
