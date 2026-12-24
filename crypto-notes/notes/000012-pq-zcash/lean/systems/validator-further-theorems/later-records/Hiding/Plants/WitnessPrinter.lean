import Hiding.HidingStatement
import NextBlock.Plants.Trees
/-! Hides bites on a prover whose messages no simulated proof shows. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H press parse frame two sheaf tn
variable {α β : Type}
/-- A family closed under calls, counted by depth. -/
structure Fam (R : ℕ → Q α → Prop) : Prop where
  mono : ∀ {n m t}, n ≤ m → R n t → R m t
  ask : ∀ {n p m k}, (∀ a, R n (k a)) → R (n + 1) (.ask p m k)
section
variable {R : ℕ → Q α → Prop} (F : Fam R) {d : ℕ}
include F
theorem Fam.chain {a n} {e : Ans → Q α} (h : ∀ y, R d (e y)) : ∀ k i f r c p s, R (d + k + 1) (chainQ a n e k i f r c p s)
  | 0, _, _, _, _, _, _ => F.ask h
  | k + 1, _, _, _, _, _, _ => F.ask fun _ => chain h k _ _ _ _ _ _
theorem Fam.call {a ro s n} {e : Ans → Q α} (l : s.length ≤ 640) (h : ∀ y, R d (e y)) : R (d + 8) (callQ a ro s n e) := F.mono (by omega) (F.chain h ..)
theorem Fam.tries {b ask co} {e : _ → Q α} (q : ∀ no k c n, (∀ a, R n (c a)) → R (n + 8) (ask no k c)) (x : R d (e none))
    (y : ∀ no (a : Ans) y, R d (e (some (no, (a 0).1.drop 32, y)))) : ∀ f no k, R (d + 8 * f) (tries b ask co e f no k)
  | 0, _, _ => x
  | f + 1, no, k => q _ _ _ (d + 8 * f) fun a => by
    split
    · exact tries q x y f _ _
    · split
      · exact F.mono (by omega) (y ..)
      · split
        · exact F.mono (by omega) x
        · exact tries q x y f _ _
theorem Fam.play {f : β → Q α} (h : ∀ a, R d (f a)) : ∀ (t : Pg 0 β) n, t.Deep n → R (d + n) (t.play (·.u.elim0) f)
  | .out a, _, _ => F.mono (by omega) (h a)
  | .ask _ k, n + 1, x => F.ask fun a => play h (k a) n (x.2 a)
  | .ask .., 0, x => absurd x.1 (by omega)
  | .press q _, _, _ => q.u.elim0
omit F in
theorem foldr_inv {ι γ} {G : ι → γ → γ} {z : γ} (I : ℕ → γ → Prop) (a : I 0 z) (b : ∀ i n y, I n y → I (n + 1) (G i y)) : ∀ L : List ι, I L.length (L.foldr G z)
  | [] => a
  | _ :: L => b _ _ _ (foldr_inv I a b L)
theorem Fam.release {Fl} {B : Prover Fl} {n c fl L g} {e : List Str → Q α} (f : g.x.Fits) (x : R d (e []))
    (y : ∀ s co τ cs, s[3]? = (if n < 3 then B.core c fl g τ else B.sim fl g.x g.po co τ).2 cs → R d (e s)) :
    R (d + (List.finRange 7).length * 2 ^ 34) (release B n c fl L [g] e) := by
  have k := f.2.1
  simp only [List.map, List.cons.injEq] at k
  unfold ByteValidator.release
  refine foldr_inv (fun m (f : List Str → Str → Str → Str → List Str → Q α) => ∀ w l ds ns cs, l.length ≤ 32 → ds.length + 64 * m ≤ 448 → R (d + m * 2 ^ 34) (f w l ds ns cs))
    (fun w l ds ns cs _ _ => F.mono (by omega) (y _ _ _ _ rfl)) (fun i m f h w l ds ns cs a b => ?_) (List.finRange 7) _ _ _ _ _ (by simp [zero]) (by simp)
  refine F.mono ?_ (F.tries (d := d + m * 2 ^ 34) (fun no k c n h => F.call ?_ h) (F.mono (by omega) x) (fun no a y => h _ _ _ _ _ ?_ ?_) _ _ _)
  · split <;> omega
  · simp [*]; omega
  · simp [(a 0).2]
  · simp; omega
end
theorem rel34 {Fl} (B : Prover Fl) : @release α _ B 3 = release B 4 := by funext; simp only [release, Nat.reduceLT, if_false, false_or, Nat.lt_irrefl]
theorem mean_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) : mean (fun x => f x + g x) = mean f + mean g := (congrArg (· / _) sum_add_distrib).trans (add_div ..)
attribute [local irreducible] release mean allQ
/-- The tree ends in E, or shows mark 3, within n calls. -/
inductive Hit (E : α → Prop) : ℕ → Q α → Prop
  | done {n a} : E a → Hit E n (.done a)
  | flag {n p m k} : m.u = 3 → Hit E (n + 1) (.ask p (some m) k)
  | ask {n p m k} : (∀ a, Hit E n (k a)) → Hit E (n + 1) (.ask p m k)
theorem Hit.mono {E : α → Prop} {n t} (h : Hit E n t) : ∀ {m}, n ≤ m → Hit E m t := by
  induction h with
  | done e => exact fun _ => .done e
  | flag e => exact fun {m} l => by obtain _ | m := m; omega; exact .flag e
  | ask _ ih => exact fun {m} l => by obtain _ | m := m; omega; exact .ask fun a => ih a (by omega)
def mk : Q α → Option Mark | .ask _ n _ => n | _ => none
theorem Hit.go {E : α → Prop} {n t} (h : Hit E n t) : ∀ (l : List Ans) g, n ≤ l.length →
    (∃ a, t.go l g = .done a ∧ E a) ∨ ∃ j < l.length, ∃ m ∈ mk (t.go (l.take j) g), m.u = 3 := by
  induction h with
  | done e => exact fun l _ _ => .inl ⟨_, by cases l <;> rfl, e⟩
  | flag e => exact fun l _ x => .inr ⟨0, by omega, _, rfl, e⟩
  | ask _ ih =>
    rintro (_ | ⟨a, l⟩) g x
    · cases x
    · exact (ih _ l _ (Nat.le_of_succ_le_succ x)).imp_right fun ⟨j, u, v⟩ => ⟨j + 1, Nat.succ_lt_succ u, v⟩
theorem play_bind {γ} {f : α → Pg 0 β} {e : β → Q γ} : ∀ t : Pg 0 α, (t.bind f).play (·.u.elim0) e = t.play (·.u.elim0) fun a => (f a).play (·.u.elim0) e
  | .out _ => rfl
  | .ask _ k => congrArg (Q.ask _ none) (funext fun a => play_bind (k a))
  | .press q _ => q.u.elim0
instance : Nonempty Lot := ⟨⟨choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance⟩⟩
variable {W : Warden} {B : Prover W.Files} (c : Cfg) (fl : W.Files) (g : Str → Grp) (tag : Str)
def pN : Pt := gpt 1 3 0 0 (role "nx") []
/-- Ask nx, have one group proved, say whether a first message other than tag came. -/
def spy : Scene W := ⟨.ask pN fun a => .prove c fl [g (a.out 32 0)] fun y => .out (c, fl, fun _ => .out (if y ≠ [] ∧ y[3]? ≠ some tag then [] else [[]], [], [])), 2 ^ 38, 1, 1⟩
noncomputable def tr (B : Prover W.Files) (n : ℕ) (σ : Fin 1 → Lot × Luck) (r : Coin) : Q (Out B.V) := (Q.ask [] none fun _ => (spy c fl g tag).Z.play B n ((List.ofFn σ)[·]?)
  (fun (c, fl, A) => (A r).play B n ((List.ofFn σ)[·]?) fun o _ => .done (c, fl, o)) 0).bind fun (c, fl, o) => (Q.done o.1).bind fun bs => .done ⟨c, fl, bs, ⟨[], [], [], [], []⟩⟩
variable {c fl g tag}
/-- pack and check end in 64 calls on statements in format, as in Tame. -/
def Quick {Fl} (B : Prover Fl) (fl : Fl) : Prop := (∀ J y i, (∀ z ∈ J, z.1.Fits) → (B.pack fl J y i).Deep 64) ∧ ∀ (x : Stmt) t s, x.Fits → (B.check fl {x with stub := t} s).Deep 64
/-- After the release: what is shown goes to a, or mark 3 comes. -/
theorem after {R : ℕ → Q α → Prop} (F : Fam R) (d : Quick B fl) {z : Grp} (f : z.x.Fits) {y : List Str} {a b : Q α}
    (u : y ≠ [] → R 1 a) (v : R 1 b) : R 129 (allQ (.out (y != []) :: [z].zipIdx.map fun (z', i) => (B.pack fl ([z].map fun y => (y.x, y.po)) y i).bind fun b =>
        if le 1808 z'.po <+: b.2.drop 32 then B.check fl {z'.x with stub := b.1} b.2 else .out false) a b) := by
  unfold allQ
  show R 129 (if (y != []) = true then Pg.play _ _ (Pg.bind _ _) else b)
  split
  · rw [play_bind]
    refine F.play (d := 65) (fun s => F.play (d := 1) (fun t => ?_) _ 64 ?_) _ 64 (d.1 _ _ _ (List.forall_mem_singleton.2 f))
    · split; exacts [u (by simpa using ‹(y != []) = true›), v]
    · split; exacts [d.2 _ _ _ f, trivial]
  · exact F.mono (by omega) v
theorem prints (d : Quick B fl)
    (ok : ∀ a : Ans, let y := g (a.out 32 0); y.x.pre = [] ∧ a.out 32 0 = y.x.nx ∧ y.x.Fits ∧ Formed B c fl [y] ∧ RelFull c (W.hm fl) y.x y.po y.w y.s y.z)
    (co : ∀ s τ cs, (B.core c fl (g s) τ).2 cs = tag) (si : ∀ x po co τ cs, (B.sim fl x po co τ).2 cs ≠ tag)
    (sm : ∀ n ∈ [1, 4], 2 * (spy c fl g tag).pr B n Play.Shadow + (spy c fl g tag).pr B n Play.Stall ≤ 1 / 4) : ¬ Hides B := fun h => by
  obtain ⟨a, -, b, -⟩ := h.2.2.2 (spy c fl g tag) one_pos
  have z : ∀ n < 3, (spy c fl g tag).pr B n Play.Says = 0 := fun n l => Pr_zero (Ω := (Coin × (Fin 1 → Lot × Luck)) × Tape (2 ^ 38) × (Fin 1 → Tape (2 ^ 38))) fun x ⟨o, e, s⟩ => by
    refine Lv.out (E := fun o : Out B.V => o.bs ≠ []) (t := tr c fl g tag B n x.1.2 x.1.1) ?_ e s
    let R := fun (_ : ℕ) (t : Q (Cfg × W.Files × Bundle)) => Lv (fun o : Out B.V => o.bs ≠ []) (t.bind fun (c, fl, o) => (Q.done o.1).bind fun bs => .done ⟨c, fl, bs, ⟨[], [], [], [], []⟩⟩)
    have F : Fam R := ⟨fun _ => id, .ask⟩
    have k : ∀ y : List Str, ¬ (y ≠ [] ∧ y[3]? ≠ some tag) → R 0 (.done (c, fl, if y ≠ [] ∧ y[3]? ≠ some tag then [] else [[]], [], [])) := fun y e => by rw [if_neg e]; exact .done nofun
    have k0 := k [] fun e => e.1 rfl
    refine .ask fun _ => .ask fun a => F.chain (d := 0) (fun a' => ?_) ..
    generalize Option.filter _ _ = L
    cases L
    · exact k0
    · have q : ∀ {n t}, R n t → R 0 t := id
      rw [Option.elim_some]
      exact q (n := 0) (F.release (d := 129) (ok a).2.2.1 (after F d (ok a).2.2.1 (absurd rfl) (F.ask (n := 0) fun _ => k0)) fun s _ _ _ e => after F d (ok a).2.2.1 (fun _ => k s fun u => u.2 (by rw [e, if_pos l, co])) (F.ask (n := 0) fun _ => k0))
  have e : ∀ σ r, tr c fl g tag B 3 σ r = tr c fl g tag B 4 σ r := fun σ r => by
    have : ∀ a : Ans, ∀ y ∈ [g (a.out 32 0)], RelFull c (W.hm fl) y.x y.po y.w y.s y.z := fun a => List.forall_mem_singleton.mpr (ok a).2.2.2.2
    simp only [tr, spy, Hg.play, rel34, eq_true (this _), implies_true]
  have e' : (spy c fl g tag).pr B 3 Play.Says = (spy c fl g tag).pr B 4 Play.Says := congrArg mean (funext fun x =>
    congrArg (fun t => let P : Play B.V 0 := ⟨x.1.1, nofun, t⟩; if P.Says (P.eff' x.2.1) then (1 : ℝ) else 0) (e x.1.2 x.1.1))
  have w : ∀ σ r (ω : Tape (2 ^ 38)), let P : Play B.V 0 := ⟨r, nofun, tr c fl g tag B 4 σ r⟩; P.Says ω ∨ P.Fails ω := fun σ r ω => by
    let φ := fun (x : Cfg × W.Files × Bundle) => match x with | (c, fl, o) => (Q.done o.1).bind fun bs => Q.done (Out.mk (V := B.V) c fl bs ⟨[], [], [], [], []⟩)
    let R := fun n (t : Q (Cfg × W.Files × Bundle)) => Hit (fun o : Out B.V => o.bs = []) n (t.bind φ)
    have F : Fam R := ⟨fun l h => h.mono l, .ask⟩
    obtain ⟨k, e, h⟩ : ∃ k : Ans → Ans → Q (Out B.V), tr c fl g tag B 4 σ r = (.ask [] none fun _ => .ask pN none fun a => .ask pN none (k a)) ∧
        ∀ a, Hit (·.bs = []) (129 + (List.finRange 7).length * 2 ^ 34) (k a a) := by
      refine ⟨_, by simp only [tr, spy, Hg.play, Q.bind, List.map, List.headD, (ok _).1]; rfl, fun a => ?_⟩
      refine (congrArg (fun L : Option (Lot × Luck) => R _ (L.elim _ _)) (Option.filter_eq_some_iff.mpr ⟨rfl, decide_eq_true ⟨(ok a).2.1, (ok a).2.2.2.1, by omega⟩⟩ : _ = some (σ 0))).mpr ?_
      exact F.release (ok a).2.2.1 (after F d (ok a).2.2.1 (absurd rfl) (.flag rfl)) fun s _ _ _ e => after F d (ok a).2.2.1
        (fun n => .done (if_pos ⟨n, fun u => si _ _ _ _ _ (Option.some.inj (e.symm.trans u))⟩)) (.flag rfl)
    have n : (List.ofFn ω).length = 2 ^ 38 := List.length_ofFn
    have p : pN ≠ [] := by decide +kernel
    have m : ∀ (P : Play B.V 0) l, (P.next l).2 = mk (P.t.go l fun _ => none) := fun P l => by unfold Play.next; cases P.t.go l fun _ => none <;> rfl
    simp only [Play.Says, Play.Fails, Play.Marks, m, e]
    generalize List.ofFn ω = l at n
    obtain _ | ⟨x, _ | ⟨a, _ | ⟨y, l⟩⟩⟩ := l
    iterate 3 simp at n
    rw [List.length_finRange] at h
    simp only [List.length_cons] at n
    refine ((h a).go l (fun q => if q = pN then some a else if q = pN then some a else if q = [] then some x else none) (by omega)).imp (fun v => by simpa only [Q.go, if_neg p, if_true, Option.getD] using v) fun ⟨j, u, v, s, t⟩ => ⟨v, ⟨j + 3, by omega, ?_⟩, t⟩
    simpa only [List.take_succ_cons, Q.go, if_neg p, if_true, Option.getD, Option.mem_def] using s
  have s : 1 ≤ (spy c fl g tag).pr B 4 Play.Says + (spy c fl g tag).pr B 4 Play.Fails := by
    refine (mean_const (Ω := (Coin × (Fin 1 → Lot × Luck)) × Tape (2 ^ 38) × (Fin 1 → Tape (2 ^ 38))) 1).ge.trans (le_trans (mean_le fun x => ?_) (mean_add _ _).le)
    rcases w x.1.2 x.1.1 _ with u | u
    · exact le_add_of_le_of_nonneg (if_pos u).ge (ite_nonneg zero_le_one le_rfl)
    · exact le_add_of_nonneg_of_le (ite_nonneg zero_le_one le_rfl) (if_pos u).ge
  have := sm 1 (by simp); have := sm 4 (by simp)
  rw [z 0 (by omega), z 1 (by omega), z 2 (by omega), e', zero_sub, abs_neg, sub_self, abs_zero] at a
  have := le_abs_self ((spy c fl g tag).pr B 4 Play.Says)
  have t : (64 * (((spy c fl g tag).T : ℝ) + 1) ^ 2 / 2 ^ 256 : ℝ) + (spy c fl g tag).R / 2 ^ 200 ≤ 1 / 8 := by simp only [spy]; norm_num
  linarith
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.prints
