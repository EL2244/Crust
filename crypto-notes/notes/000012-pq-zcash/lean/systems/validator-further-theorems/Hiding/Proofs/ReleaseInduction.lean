import Hiding.Proofs.JoinInterface
import Authority.AuthorityProofs.StalePointHop
/-! Release, approval and play in pieces, with tags on marks; rules of induction. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open CallFormat
variable {α β γ : Type}
def tlZ (o i : ℕ) (s : Str) : Str := (H s).take 60 ++ le 3 o ++ le 1 (i + 1)
structure Rz where
  (hd pre w' : Str) (o : ℕ) (nxt : Fin 7 → List Str → List Str → List Str) (fin : Str → Str → List Str → List Str)
abbrev bts (i : Fin 7) : ℕ := if i = 6 then 20 else 18
def rounds (d : Rz) (tag : Fin 7 → ℕ → Fin 2 → ℕ) (put : Fin 7 → Fin 2 → Option Ans) (use : Fin 7 → List Str → Fin 2 → Ans → Option Str) (e : List Str → Q α)
    (L : List (Fin 7)) : List Str → Str → Str → Str → List Str → Q α :=
  L.foldr (fun (i : Fin 7) f w l ds ns cs => tries (bts i) (fun no k => let s := sheaf i no w 2 0
    callQ 4 "q" (d.hd ++ l ++ ds ++ tlZ d.o i s) (some ⟨tag i no k, d.pre, s, s, d.w', put i k⟩)) (use i cs) (·.elim (e []) fun z =>
      f (d.nxt i w (cs ++ [z.2.2])) z.2.1 (ds ++ tlZ d.o i (sheaf i z.1 w 2 0)) (ns ++ le 4 z.1) (cs ++ [z.2.2])) (2 ^ (bts i + 11)) 0 0) fun _ _ ds ns cs => e (d.fin ds ns cs)
variable {W : Warden} (B : Prover W.Files) (n : ℕ)
abbrev Bd := Str × (List Str → Str) × (ℕ → Str) × List Str
def rdz (a : Ans) : Str := a.out 32704 1
/-- All of a group but its key; no key of L is read. -/
def bodyOf (c : Cfg) (fl : W.Files) (L : Lot) (x : Stmt) (y : Grp) (j : Fin 8) : Bd :=
  let co := (List.finRange 7).foldl (fun l i => l ++ [rdz (L.ans i (if B.plain fl x (l ++ [rdz (L.ans i 0)]) then 0 else 1))]) []
  let b := if n < 3 then B.core c fl y (L.sy j) else B.sim fl y.x y.po co (L.sy j); let cs := fun p => (L.salt j (.ofNat _ p)).1 ++ b.1 p
  let lv := (Array.range 65536).map fun p => if n < 2 ∨ p ∈ B.places co[6]! then H (frame 28 0 (cs p)) else L.leaf j (.ofNat _ p)
  (x.nx ++ le 1696 y.po ++ H (frame 31 (5 * 2 ^ 40) (le 112 (y.po / 2 ^ 13568) ++ (List.range 64).flatMap (tn 29 (lv[·]!) 10))), b.2, cs, lv.toList)
def c1z (κ s : Str) : Str := H (frame 30 (2 ^ 32) (κ ++ s))
def wOf (G : List (Str × Bd)) : List Str := G.map fun y => c1z y.1 y.2.1
def rzOf (x : Stmt) (G : List (Str × Bd)) (κ : Str) : Rz := ⟨x.ty ++ x.nx ++ x.nr, x.pre, (sheaf 0 0 ((G.take 1).map (c1z κ ·.2.1) ++ (wOf G).tail) 2 0).take 128, x.g / 8,
  fun i w cs => (w.zip G).map fun z => H (two 30 ((i + 2) * 2 ^ 32) z.1 (H (frame 31 (6 * 2 ^ 40 + i + 2) (x.nx ++ z.2.2.2.1 cs)))),
  fun ds ns cs => ds :: ns :: G.flatMap fun g => g.1 :: (List.range 6).map (fun i => g.2.2.1 (cs.take (i + 1))) ++
    g.2.2.2.2 ++ ((List.range 65536).filter (· ∈ B.places cs[6]!)).map g.2.2.2.1⟩
abbrev hdX (J : List Grp) : Stmt := (J.map (·.x)).headD default
def GOf (c : Cfg) (fl : W.Files) (J : List Grp) (L : Lot) : List (Str × Bd) := J.zipIdx.map fun z => ((L.key (.ofNat 8 z.2)).1, bodyOf B n c fl L (hdX J) z.1 (.ofNat 8 z.2))
def relT (tag : Fin 7 → ℕ → Fin 2 → ℕ) (c : Cfg) (fl : W.Files) (J : List Grp) (L : Lot) (e : List Str → Q α) : Q α := let G := GOf B n c fl J L
  rounds (rzOf B (hdX J) G L.key') tag (fun i k => if n < 1 then none else L.ans i k)
    (fun i cs k a => (some (rdz (if n < 1 then a else L.ans i k))).filter fun y => B.plain fl (hdX J) (cs ++ [y])) e (List.finRange 7) (wOf G) (zero 32) [] [] []
attribute [local irreducible] H callQ ByteValidator.tn frame two List.range Array.range Ans.out tries sheaf List.finRange le in
theorem release_eq (c fl L J) (e : List Str → Q α) : release B n c fl L J e = relT B n (fun _ _ _ => 1) c fl J L e := by
  unfold release relT rounds rzOf GOf wOf c1z bodyOf rdz tlZ
  rfl
def apOf (W : Warden) (h : Str) (q : Req 1) (z pc : Str) (L : Luck) : Req 1 × Str × Dat := let L := {L with tk := default, key := default, key' := default}
  if n < 3 then (q, lk h q.k (vk z), dat (W.dev h) (n + 2) z (lk h q.k (vk z)) [] L q) else let q := {q with k := ⟨zero 32, rfl⟩}
    let pc := lk (.zipWith (· ^^^ ·) pc (lk [] (zero 32) [])) (zero 32) [1]; (q, pc, dat (W.dev h) 5 [] pc [] L q)
def appT (tag : Fin 3 → ℕ) (fl : W.Files) (q : Req 1) (z pc : Str) (L : Luck) (e : List Str → Q α) : Q α := let a := apOf n W (W.hm fl) q z pc L
  Nat.repeat (fun t => .ask [] none fun _ => t) 4 (three a.1 L.key L.key' a.2.1 a.2.2 tag (fun i => if n < 1 then none else L.ans i)
    (fun i a => rdc i (if n < 1 then a else L.ans i)) e)
attribute [local irreducible] three lk vk rdc in
theorem approval_eq (fl q z pc L) (e : List Str → Q α) : approval (W := W) n (W.hm fl) q z pc L e = appT n (fun _ => 0) fl q z pc L e := by
  have d : ∀ D m z pc tk (q : Req 1), dat D (m + 2) z pc tk L q = dat D (m + 2) z pc [] {L with tk := default, key := default, key' := default} q :=
    fun _ m _ _ _ _ => by simp only [dat, show ¬ m + 2 < 2 by omega, if_false]
  unfold approval appT apOf
  split_ifs <;> simp (disch := omega) only [press_eq, pre, d _ 3, d _ n, if_pos, if_neg, Fin.val_eq_zero]
  omega
variable (rel : ℕ → Cfg → W.Files → List Grp → Lot → (List Str → Q β) → Q β) (app : ℕ → W.Files → Req 1 → Str → Str → Luck → (List Str → Q β) → Q β)
noncomputable def Hg.gen (σ : ℕ → Option (Lot × Luck)) (e : α → ℕ → Q β) : Hg W.Files α → ℕ → Q β
  | out o, j => e o j
  | ask p k, j => .ask p none fun a => (k a).gen σ e j
  | plant d k, j => let s := frame 26 0 d; .ask [] (some ⟨2, [], s, two 12 0 (H s) [], [], none⟩) fun _ => k.gen σ e j
  | prove c fl J k, j => let f := fun y => (k y).gen σ e (j + 1)
    callQ 1 "nx" (hdX J).pre none fun a => ((σ j).filter fun _ => a.out 32 0 = (hdX J).nx ∧ Formed B c fl J ∧
      (n < 4 → ∀ y ∈ J, RelFull c (W.hm fl) y.x y.po y.w y.s y.z)).elim (f []) fun L => rel j c fl J L.1 fun y =>
      allQ (ckG B fl J y) (f y) (flag 3 (f []))
  | approve fl q z pc k, j => let f := fun y => (k y).gen σ e (j + 1)
    ((σ j).filter fun _ => B.ok fl [] ∧ (n < 4 → pc = lk (W.hm fl) q.k (vk z))).elim (f []) fun L => app j fl q z pc L.2 fun y =>
      allQ (ckA B fl q pc y) (f y) (flag 3 (f []))
theorem play_eq (σ) (e : α → ℕ → Q β) (Z : Hg W.Files α) : Z.play B n σ e = Z.gen B n (fun _ => relT B n fun _ _ _ => 1) (fun _ => appT n fun _ => 0) σ e := by
  induction Z with
  | out => rfl
  | ask _ _ ih | plant _ _ ih | prove _ _ _ _ ih => funext; simp only [Hg.play, Hg.gen, ih, release_eq, ckG]
  | approve _ _ _ _ _ ih => funext; simp only [Hg.play, Hg.gen, ih, ← approval_eq]; rfl
section
variable {R : Q β → Q γ → Prop} (r : ∀ p k k', (∀ y, R (k y) (k' y)) → R (.ask p none k) (.ask p none k'))
theorem tries_rel {b ask ask' co co' e e'} (h : ∀ no k t t', (∀ a : Ans, (val (a 0).1 % 2 ^ b = 0 → co k a = co' k a) → R (t a) (t' a)) → R (ask no k t) (ask' no k t'))
    (u : ∀ z, R (e z) (e' z)) : ∀ f no k, R (tries b ask co e f no k) (tries b ask' co' e' f no k)
  | 0, _, _ => u _
  | f + 1, _, k => h _ _ _ _ fun a v => by
    by_cases z : val (a 0).1 % 2 ^ b = 0
    · rw [if_neg (not_not.2 z), if_neg (not_not.2 z), v z]
      cases co' k a
      exacts [by dsimp only; split_ifs; exacts [u _, tries_rel h u f _ _], u _]
    · rw [if_pos z, if_pos z]; exact tries_rel h u f _ _
theorem rounds_rel {d : Rz} {tag tag' put put' use use' e e'} (h : ∀ (i : Fin 7) no k cs x s t t', (∀ a : Ans, (val (a 0).1 % 2 ^ bts i = 0 → use i cs k a = use' i cs k a) → R (t a) (t' a)) →
    R (callQ 4 "q" (d.hd ++ x ++ tlZ d.o i s) (some ⟨tag i no k, d.pre, s, s, d.w', put i k⟩) t) (callQ 4 "q" (d.hd ++ x ++ tlZ d.o i s) (some ⟨tag' i no k, d.pre, s, s, d.w', put' i k⟩) t'))
    (u : ∀ y, R (e y) (e' y)) : ∀ L w l ds ns cs, R (rounds d tag put use e L w l ds ns cs) (rounds d tag' put' use' e' L w l ds ns cs)
  | [], _, _, _, _, _ => u _
  | i :: L, _, l, ds, _, cs => tries_rel (fun no k t t' v => List.append_assoc d.hd l ds ▸ h i no k cs _ _ t t' v) (fun | none => u _ | some _ => rounds_rel h u L ..) ..
theorem three_rel {q : Req 1} {key key' pc d tag tag' put put' use use' e e'} (h : ∀ i (l ds : Str) a b c t t', l.length = 32 → ds.length % 64 = 60 → (∀ y, use i y = use' i y → R (t y) (t' y)) →
    R (callQ 4 "q a" (inq q l i ds) (some ⟨tag i, q.m, a, b, c, put i⟩) t) (callQ 4 "q a" (inq q l i ds) (some ⟨tag' i, q.m, a, b, c, put' i⟩) t'))
    (u : ∀ y, R (e y) (e' y)) : R (three q key key' pc d tag put use e) (three q key key' pc d tag' put' use' e') := by
  dsimp only [three]
  refine h _ _ _ _ _ _ _ _ rfl (by simp [H_len]) fun a x => ?_
  rw [x]
  refine h _ _ _ _ _ _ _ _ (lnk_len _) (by simp [nxOf, H_len]) fun b x => ?_
  rw [x]
  refine h _ _ _ _ _ _ _ _ (lnk_len _) (by simp [nxOf, H_len]) fun c x => ?_
  rw [x]
  exact u _
include r
theorem chain_rel {a n n' e e'} (h : ∀ p, R (.ask p n e) (.ask p n' e')) : ∀ k i f s c p d, R (chainQ a n e k i f s c p d) (chainQ a n' e' k i f s c p d)
  | 0, _, _, _, _, _, _ => h _
  | k + 1, _, _, _, _, _, _ => r _ _ _ fun _ => chain_rel h k _ _ _ _ _ _
theorem pg_rel {e e'} (u : ∀ a, R (e a) (e' a)) : ∀ t : Pg 0 α, R (t.play (·.u.elim0) e) (t.play (·.u.elim0) e')
  | .out _ => u _
  | .ask _ k => r _ _ _ fun a => pg_rel u (k a)
  | .press q _ => q.u.elim0
theorem all_rel {a a' b b'} (x : R a a') (y : R b b') : ∀ l, R (allQ l a b) (allQ l a' b')
  | [] => x
  | t :: l => pg_rel r (fun | true => all_rel x y l | false => y) t
theorem idle_rel {t t'} (x : R t t') : R (Nat.repeat (fun t => .ask [] none fun _ => t) 4 t) (Nat.repeat (fun t => .ask [] none fun _ => t) 4 t') :=
  r _ _ _ fun _ => r _ _ _ fun _ => r _ _ _ fun _ => r _ _ _ fun _ => x
end
variable {B n rel app}
/-- nx is the rule for the call of nx: its answer a is known to the rest by N a. -/
theorem gen_rel {R : ℕ → Q β → Q γ → Prop} {N : ℕ → Str → Str → Q β → Q γ → Prop} {n' rel' app' σ σ'} (g : n < 4 ↔ n' < 4) (s : ∀ j, (σ j).isSome = (σ' j).isSome)
    (r : ∀ j p k k', (∀ y, R j (k y) (k' y)) → R j (.ask p none k) (.ask p none k')) (dn : ∀ j t t', R (j + 1) t t' → R j t t' ∧ ∀ x y, N j x y t t')
    (nx : ∀ j x k k', (∀ a : Ans, N j x (a.out 32 0) (k a) (k' a)) → R j (callQ 1 "nx" x none k) (callQ 1 "nx" x none k'))
    (fl : ∀ j u a b t t', u = 3 ∨ u = 2 ∧ (∃ d, a = frame 26 0 d ∧ b = two 12 0 (H a) []) → R j t t' → let m := some ⟨u, [], a, b, [], none⟩; R j (.ask [] m fun _ => t) (.ask [] m fun _ => t'))
    (x : ∀ j, ∀ L ∈ σ j, ∀ L' ∈ σ' j, ∀ e e', (∀ y, R (j + 1) (e y) (e' y)) → (∀ c fl J, Formed B c fl J → N j (hdX J).pre (hdX J).nx (rel j c fl J L.1 e) (rel' j c fl J L'.1 e')) ∧
      ∀ fl q z pc, R j (app j fl q z pc L.2 e) (app' j fl q z pc L'.2 e')) {e e'} (u : ∀ o j, R j (e o j) (e' o j)) (Z : Hg W.Files α) :
    ∀ j, R j (Z.gen B n rel app σ e j) (Z.gen B n' rel' app' σ' e' j) := by
  have k : ∀ {j} {P : Q β → Q γ → Prop} (c : Prop) {i : Decidable c} {a a' f f'}, P a a' → (∀ L ∈ σ j, ∀ L' ∈ σ' j, c → P (f L) (f' L')) →
      P (((σ j).filter fun _ => c).elim a f) (((σ' j).filter fun _ => c).elim a' f') := fun {j _} c _ _ _ _ _ a b => by
    have := s j
    revert b this
    cases σ j <;> cases σ' j <;> rintro b ⟨⟩
    exacts [a, by by_cases h : c <;> simp only [Option.filter, h, decide_true, decide_false, if_true]; exacts [b _ rfl _ rfl h, a]]
  induction Z with
  | out => exact u _
  | ask _ _ ih => exact fun j => r _ _ _ _ fun _ => ih _ j
  | plant _ _ ih => exact fun j => fl _ _ _ _ _ _ (.inr ⟨rfl, _, rfl, rfl⟩) (ih j)
  | prove _ _ _ _ ih =>
    simp only [Hg.gen, g]
    exact fun j => nx _ _ _ _ fun a => k _ ((dn _ _ _ (ih _ _)).2 _ _) fun L m L' m' c => c.1 ▸ (x j L m L' m' _ _ fun y =>
      all_rel (r _) (ih _ _) (fl _ _ _ _ _ _ (.inl rfl) (ih _ _)) _).1 _ _ _ c.2.1
  | approve _ _ _ _ _ ih =>
    simp only [Hg.gen, g]
    exact fun j => k _ (dn _ _ _ (ih _ _)).1 fun L m L' m' _ => (x j L m L' m' _ _ fun y => all_rel (r _) (ih _ _) (fl _ _ _ _ _ _ (.inl rfl) (ih _ _)) _).2 ..
theorem play_bind (σ) (f : β → Q γ) (e : α → ℕ → Q β) (Z : Hg W.Files α) (j) : (Z.play B n σ e j).bind f = Z.play B n σ (fun o j => (e o j).bind f) j := by
  have r : ∀ {n} p (k : Ans → Q β) k', (∀ y, (k y).bind f = k' y) → (Q.ask p n k).bind f = .ask p n k' := fun p _ _ h => congrArg _ (funext h)
  have c : ∀ {a ro d n} {k : Ans → Q β} {k'}, (∀ y, (k y).bind f = k' y) → (callQ a ro d n k).bind f = callQ a ro d n k' := fun h => funext h ▸ chain_bind ..
  rw [play_eq, play_eq]
  exact gen_rel (R := fun _ t t' => t.bind f = t') (N := fun _ _ _ t t' => t.bind f = t') .rfl (fun _ => rfl) (fun _ => r) (fun _ _ _ h => ⟨h, fun _ _ => h⟩)
    (fun _ _ _ _ => c) (fun _ _ _ _ _ _ _ h => r _ _ _ fun _ => h) (fun _ _ m _ m' _ _ h => Option.some.inj (m.symm.trans m') ▸
      ⟨fun _ _ _ _ => rounds_rel (R := fun t t' => t.bind f = t') (fun _ _ _ _ _ _ _ _ h => c fun _ => h _ fun _ => rfl) h .., fun _ _ _ _ =>
        idle_rel (R := fun t t' => t.bind f = t') r (three_rel (R := fun t t' => t.bind f = t') (fun _ _ _ _ _ _ _ _ _ _ h => c fun _ => h _ rfl) h)⟩) (fun _ _ => rfl) Z j
theorem Formed.hd {c fl J} (h : Formed B c fl J) : ((hdX J).ty.length = 32 ∧ (hdX J).nx.length = 32 ∧ (hdX J).nr.length = 32) ∧ 0 < J.length ∧ J.length ≤ 8 := by
  obtain ⟨y, a, b, h⟩ := h
  obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.1 a
  have := (h (y, 0) (.head _)).2.2.1.2.1
  simp only [List.map, List.cons.injEq] at this
  exact ⟨show y.x.ty.length = 32 ∧ y.x.nx.length = 32 ∧ y.x.nr.length = 32 by omega, Nat.succ_pos _, b ▸ min_le_left _ _⟩
theorem tries_ind {P : ℕ → Fin 2 → Q α → Prop} {b M ask co e} (z : ∀ no k, P no k (e none)) (h : ∀ no < M, ∀ k t, (∀ a : Ans, if val (a 0).1 % 2 ^ b = 0 then
    k = 0 ∧ P (no + 1) 1 (t a) ∨ t a = e none ∨ ∃ y, t a = e (some (no, lnk a, y)) else P (no + 1) k (t a)) → P no k (ask no k t)) :
    ∀ f no k, no + f = M → P no k (tries b ask co e f no k)
  | 0, _, _, _ => z ..
  | f + 1, _, k, u => h _ (by omega) _ _ fun a => by
    by_cases x : val (a 0).1 % 2 ^ b = 0
    · rw [if_pos x, if_neg (· x)]
      cases co k a
      exacts [by dsimp only; split_ifs; exacts [.inr (.inl rfl), .inl ⟨by omega, tries_ind z h f _ _ (by omega)⟩], .inr (.inr ⟨_, rfl⟩)]
    · rw [if_neg x, if_pos x]; exact tries_ind z h f _ _ (by omega)
end ByteValidator
