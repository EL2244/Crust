import Join.RealCalls
import PolyMultipliers.LevelsAsOracleProofs
/-! The seals' oracle G', sampled lazily inside any program. Calls hold digests; a format says how a round and a column are read
by following them. An extraction proof in the random-oracle model for such formats, which reads no label. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems PolyMultLevels.Iop
section
variable {Pos Col Str A O : Type} [Fintype A] [Inhabited Col] (ν : Law A) (ε : ℝ) (good : O × List (Pos → Col) → Prop)
/-- Round by round, on answers: an answer gives a coin that leaves safety with chance at most ε. Labels are not read. -/
def Safe : (π : PolyMultLevels.Iop Pos Col O) → π.Format Str A → List (Pos → Col) → Prop
  | .done o, _, Us => good (o, Us)
  | .send _ k, f, Us => ∀ m, Safe (k m) (f.2 m) Us
  | @PolyMultLevels.Iop.coin _ _ _ _ _ _ k, f, Us => ν.P (fun a => ∃ c, f.1 a = some c ∧ ¬ Safe (k c) (f.2 c) Us) ≤ ε
  | .commit k, f, Us => ∀ U, Safe k f (Us ++ [U])
  | .read j x k, f, Us => Safe (k (Us[j]?.getD default x)) (f _) Us
variable {ν ε good} {Lab : Type} {D : Lab → Pos → Col} {s : Str}
theorem Safe.step (e0 : 0 ≤ ε) (rt : Lab) (π : PolyMultLevels.Iop Pos Col O) : ∀ f (rs : List Lab), Safe ν ε good π f (rs.map D) →
    ν.P (fun a => ∃ p, Step (fun l x c => c = D l x) s rt a p π f rs ∧ ¬ Safe ν ε good p.1 p.2.1 (p.2.2.map D)) ≤ ε := by
  have no : ∀ {E : A → Prop}, (∀ a, ¬ E a) → ν.P E ≤ ε := fun h => (ν.P_mono h).trans (ν.P_false.trans_le e0)
  induction π with
  | done o => exact fun _ _ _ => no fun _ ⟨_, e, _⟩ => e
  | send _ _ ih =>
    intro f rs h
    cases e : f.1 s with
    | none => exact no fun _ ⟨_, ⟨_, e', _⟩, _⟩ => nomatch e.symm.trans e'
    | some m => exact (ν.P_mono fun _ ⟨p, ⟨_, e', x⟩, y⟩ => ⟨p, by cases e.symm.trans e'; exact x, y⟩).trans (ih m _ rs (h m))
  | coin => exact fun _ _ => le_trans (ν.P_mono fun _ ⟨_, ⟨c, e, x⟩, y⟩ => ⟨c, e, by subst x; exact y⟩)
  | commit _ ih => exact fun f rs h => ih f _ (by simpa using h (D rt))
  | read j x _ ih =>
    intro f rs h
    cases e : rs[j]? with
    | none => exact no fun _ ⟨_, ⟨_, _, e', _⟩, _⟩ => nomatch e.symm.trans e'
    | some l =>
      refine le_trans (ν.P_mono ?_) (ih (D l x) _ rs (by rw [Safe, List.getElem?_map, e] at h; exact h))
      rintro a ⟨p, ⟨_, _, e', rfl, y⟩, z⟩
      cases e.symm.trans e'
      exact ⟨p, y, z⟩
theorem Safe.ends {op : Lab → Pos → Col → Prop} (ho : ∀ l x c, op l x c → c = D l x) {o} {rs : List Lab} (π : PolyMultLevels.Iop Pos Col O) :
    ∀ f, Ends op s rs o π f → Safe ν ε good π f (rs.map D) → good (o, rs.map D) := by
  induction π with
  | done o' => exact fun _ (e : o' = o) h => e ▸ h
  | send _ _ ih => exact fun _ ⟨m, _, e⟩ h => ih m _ e (h m)
  | coin => exact fun _ e => e.elim
  | commit => exact fun _ e => e.elim
  | read j x _ ih =>
    rintro f ⟨l, c, e1, e2, e⟩ h
    obtain rfl := ho l x c e2
    exact ih _ _ e (by rw [Safe, List.getElem?_map, e1] at h; exact h)
end

/-- The calls W to G', answered in A. g w k: call w gave digest k. Opens g k x c: column x under root k is c. Says g w p k s: w is
the call of a round after the round that gave p (none: the first), with root k and messages s. Both follow digests only. -/
structure Wires (A Pos Col Str : Type) [Fintype A] where
  (W Lab : Type)
  [fL : Fintype Lab]
  ν : Law A
  lab : A → Lab
  unif : ∀ k, ν.P (lab · = k) ≤ 1 / Fintype.card Lab
  flds : W → List Lab
  three : ∀ w, (flds w).length ≤ 3
  Opens : (W → Lab → Prop) → Lab → Pos → Col → Prop
  Says : (W → Lab → Prop) → W → Option Lab → Lab → Str → Prop
  reachO : ∀ g g' (t : Lab → Prop), (∀ w k, g w k → t k → g' w k ∧ ∀ k' ∈ flds w, t k') → ∀ k x c, t k → Opens g k x c → Opens g' k x c
  reachS : ∀ g g' (t : Lab → Prop), (∀ w k, g w k → t k → g' w k ∧ ∀ k' ∈ flds w, t k') → ∀ w p k s, (∀ k' ∈ flds w, t k') →
    Says g w p k s → Says g' w p k s ∧ t k ∧ ∀ k' ∈ p, t k'
  uniqO : ∀ g k x c c', Bij g → Opens g k x c → Opens g k x c' → c = c'
  uniqS : ∀ g w p k s p' k' s', Bij g → Says g w p k s → Says g w p' k' s' → p = p' ∧ k = k' ∧ s = s'
attribute [instance] Wires.fL
namespace Wires
variable {A Pos Col Str O : Type} [Fintype A] [Inhabited Col] (V : Wires A Pos Col Str)
abbrev Tab := V.W → Option A
def gr (tr : V.Tab) (w : V.W) (k : V.Lab) : Prop := ∃ a, tr w = some a ∧ V.lab a = k
/-- The oracle under a root; columns that the table lacks read as the default. -/
noncomputable def desc (tr : V.Tab) (k : V.Lab) (x : Pos) : Col := if h : ∃ c, V.Opens (V.gr tr) k x c then h.choose else default
variable (π : PolyMultLevels.Iop Pos Col O) (f : π.Format Str A)
inductive Chain (tr : V.Tab) (op : V.Lab → Pos → Col → Prop) : Option V.Lab → Place Pos Col O Str A V.Lab → Prop
  | init : Chain tr op none ⟨π, f, []⟩
  | step {l p w k s a p'} : Chain tr op l p → V.Says (V.gr tr) w l k s → tr w = some a → Step op s k a p' p.1 p.2.1 p.2.2 →
      Chain tr op (some (V.lab a)) p'
/-- The table holds a whole run of the verifier, with output o and roots rs. -/
def Holds (tr : V.Tab) (o : O) (rs : List V.Lab) : Prop :=
  ∃ l p s, V.Chain π f tr (V.Opens (V.gr tr)) l p ∧ Ends (V.Opens (V.gr tr)) s p.2.2 o p.1 p.2.1 ∧ rs = p.2.2
variable (ε : ℝ) (good : O × List (Pos → Col) → Prop)
structure Inv (seen : List V.Lab) (tr : V.Tab) : Prop where
  old : ∀ w k, V.gr tr w k → k ∈ seen ∧ ∀ k' ∈ V.flds w, k' ∈ seen
  bij : Bij (V.gr tr)
  safe : ∀ l p, V.Chain π f tr (fun l x c => c = V.desc tr l x) l p → Safe V.ν ε good p.1 p.2.1 (p.2.2.map (V.desc tr))
variable {V π f ε good} {tr : V.Tab} {seen : List V.Lab}
theorem Chain.det (b : Bij (V.gr tr)) {D : V.Lab → Pos → Col} {l p} (h : V.Chain π f tr (fun l x c => c = D l x) l p) :
    ∀ {l' p'}, V.Chain π f tr (fun l x c => c = D l x) l' p' → l = l' → p = p' := by
  induction h with
  | init => rintro _ _ (_ | _) e; exacts [rfl, nomatch e]
  | step _ y t s ih =>
    rintro _ _ (_ | ⟨c, y', t', s'⟩) e
    · exact nomatch e
    cases b.2 _ _ _ ⟨_, t, rfl⟩ ⟨_, t', (Option.some.inj e).symm⟩
    cases t.symm.trans t'
    obtain ⟨rfl, rfl, rfl⟩ := V.uniqS _ _ _ _ _ _ _ _ b y y'
    cases ih c rfl
    exact step_det _ _ _ s s'
theorem Inv.sound (h : V.Inv π f ε good seen tr) {o rs} : V.Holds π f tr o rs → good (o, rs.map (V.desc tr)) := by
  rintro ⟨l, p, s, c, e, rfl⟩
  have ho : ∀ l x c, V.Opens (V.gr tr) l x c → c = V.desc tr l x := fun l x c y => by
    rw [desc, dif_pos ⟨c, y⟩]; exact V.uniqO _ _ _ _ _ h.bij y (Exists.choose_spec ⟨c, y⟩)
  refine Safe.ends ho _ _ e (h.safe l p ?_)
  clear e
  induction c with
  | init => exact .init
  | step _ y t s ih => exact .step ih y t (step_mono (T := fun _ => True) (fun l _ => ho l) trivial _ _ _ (fun _ _ => trivial) s).1
theorem start (h : Safe V.ν ε good π f []) : V.Inv π f ε good [] fun _ => none :=
  have n : ∀ w k, ¬ V.gr (fun _ => none) w k := fun _ _ ⟨_, x, _⟩ => nomatch x
  ⟨fun _ _ x => (n _ _ x).elim, ⟨fun _ _ _ x => (n _ _ x).elim, fun _ _ _ x => (n _ _ x).elim⟩, by
    rintro _ _ (_ | ⟨_, _, t, _⟩); exacts [h, nomatch t]⟩
theorem Inv.step (h : V.Inv π f ε good seen tr) {w a} (n : tr w = none) (fr : V.lab a ∉ V.flds w ++ seen)
    (ok : ∀ l p k s p', V.Chain π f tr (fun l x c => c = V.desc tr l x) l p → V.Says (V.gr tr) w l k s →
      Step (fun l x c => c = V.desc tr l x) s k a p' p.1 p.2.1 p.2.2 → Safe V.ν ε good p'.1 p'.2.1 (p'.2.2.map (V.desc tr))) :
    V.Inv π f ε good (V.lab a :: (V.flds w ++ seen)) (Function.update tr w (some a)) := by
  have up : ∀ w' k, V.gr (Function.update tr w (some a)) w' k → (w' = w ∧ V.lab a = k) ∨ V.gr tr w' k := fun w' k ⟨b, e, l⟩ => by
    rw [Function.update_apply] at e; split_ifs at e with c; exacts [.inl ⟨c, Option.some.inj e ▸ l⟩, .inr ⟨b, e, l⟩]
  have bk : ∀ u k, V.gr (Function.update tr w (some a)) u k → k ∈ V.flds w ++ seen →
      V.gr tr u k ∧ ∀ k' ∈ V.flds u, k' ∈ V.flds w ++ seen := fun u k e s =>
    (up u k e).elim (fun c => absurd (c.2 ▸ s) fr) fun e => ⟨e, fun k' x => List.mem_append_right _ ((h.old _ _ e).2 k' x)⟩
  have ds : ∀ k ∈ V.flds w ++ seen, V.desc (Function.update tr w (some a)) k = V.desc tr k := fun k m => funext fun x => by
    have : V.Opens (V.gr (Function.update tr w (some a))) k x = V.Opens (V.gr tr) k x := funext fun c => propext
      ⟨V.reachO _ _ _ bk _ _ _ m, V.reachO _ _ (fun _ => True) (fun u k ⟨b, e, l⟩ _ => ⟨⟨b, by
        rwa [Function.update_of_ne fun c : u = w => by subst c; exact nomatch n.symm.trans e], l⟩, fun _ _ => trivial⟩) _ _ _ trivial⟩
    unfold desc; rw [this]
  refine ⟨fun u k e => ?_, ⟨fun u k k' ⟨_, e, l⟩ ⟨_, e', l'⟩ => l ▸ l' ▸ congrArg _ (Option.some.inj (e.symm.trans e')),
    fun u u' k e e' => ?_⟩, fun l p c => ?_⟩
  · rcases up u k e with ⟨rfl, rfl⟩ | e
    exacts [⟨.head _, fun _ x => .tail _ (List.mem_append_left _ x)⟩,
      (h.old _ _ e).imp (fun x => .tail _ (List.mem_append_right _ x)) fun x _ y => .tail _ (List.mem_append_right _ (x _ y))]
  · rcases up u k e with c | c <;> rcases up u' k e' with c' | c'
    exacts [c.1.trans c'.1.symm, absurd (List.mem_append_right _ (c.2 ▸ (h.old _ _ c').1)) fr,
      absurd (List.mem_append_right _ (c'.2 ▸ (h.old _ _ c).1)) fr, h.bij.2 _ _ _ c c']
  have key : (∀ r ∈ p.2.2, r ∈ V.flds w ++ seen) ∧ Safe V.ν ε good p.1 p.2.1 (p.2.2.map (V.desc tr)) ∧
      (l ≠ some (V.lab a) → V.Chain π f tr (fun l x c => c = V.desc tr l x) l p) := by
    induction c with
    | init => exact ⟨nofun, h.safe _ _ .init, fun _ => .init⟩
    | @step l _ u _ _ b _ _ y0 t s0 ih =>
      have e := up u _ ⟨b, t, rfl⟩
      obtain ⟨y, m, m'⟩ := V.reachS _ _ _ bk _ _ _ _ (e.elim (fun c _ x => List.mem_append_left _ (c.1 ▸ x))
        fun c _ x => List.mem_append_right _ ((h.old _ _ c).2 _ x)) y0
      have c := ih.2.2 fun e => fr (m' _ e)
      obtain ⟨s, r⟩ := step_mono (opens' := fun l x c => c = V.desc tr l x) (fun l m x c (e : c = _) => ds l m ▸ e) m _ _ _ ih.1 s0
      by_cases uw : u = w
      · subst uw
        cases (Function.update_self _ _ _).symm.trans t
        exact ⟨r, ok _ _ _ _ _ c y s, fun e => absurd rfl e⟩
      · have c' := c.step y (by rwa [Function.update_of_ne uw] at t) s
        exact ⟨r, h.safe _ _ c', fun _ => c'⟩
  rw [List.map_congr_left fun r m => ds r (key.1 r m)]
  exact key.2.1
theorem hit (l : List V.Lab) : V.ν.P (V.lab · ∈ l) ≤ l.length / Fintype.card V.Lab := by
  induction l with
  | nil => simpa using (Law.P_false _).le
  | cons k l ih =>
    refine le_trans (Law.P_mono _ fun _ => List.mem_cons.mp) ((Law.P_or _ _ _).trans ((add_le_add (V.unif k) ih).trans_eq ?_))
    rw [List.length_cons]; push_cast; ring
/-- A new call breaks the invariant with chance ε, or by a digest seen before. -/
theorem Inv.fresh (h : V.Inv π f ε good seen tr) (e0 : 0 ≤ ε) {w} (n : tr w = none) :
    V.ν.P (fun a => ¬ V.Inv π f ε good (V.lab a :: (V.flds w ++ seen)) (Function.update tr w (some a))) ≤
      ε + (V.flds w ++ seen).length / Fintype.card V.Lab := by
  by_cases ex : ∃ l p k s, V.Chain π f tr (fun l x c => c = V.desc tr l x) l p ∧ V.Says (V.gr tr) w l k s
  · obtain ⟨l, p, k, s, c, y⟩ := ex
    refine le_trans (Law.P_mono _ fun a x => by_contra fun z => x ?_) ((Law.P_or _ _ _).trans
      (add_le_add (Safe.step (s := s) e0 k _ _ _ (h.safe _ _ c)) (hit _)))
    refine h.step n (fun m => z (.inr m)) fun _ _ _ _ p' c' y' t => by_contra fun u => z (.inl ⟨p', ?_, u⟩)
    obtain ⟨rfl, rfl, rfl⟩ := V.uniqS _ _ _ _ _ _ _ _ h.bij y y'
    cases c.det h.bij c' rfl
    exact t
  · exact le_trans (Law.P_mono _ fun a x => by_contra fun z => x (h.step n z fun _ _ _ _ _ c y => absurd ⟨_, _, _, _, c, y⟩ ex))
      ((hit _).trans (le_add_of_nonneg_left e0))
end Wires

variable {Q Md Ans Gb Out : Type} [Fintype Ans] [Fintype Gb] (O : Oracle (Q × Md) Ans) (fl : Q × Md → Law (Gb × Ans))
namespace Prog
/-- The mean of k on the output, plus m for each new query. -/
noncomputable def paid (m : ℝ) (k : Out → ℝ) : Prog Q Md Ans Gb Out → Table Q Ans Gb → ℝ
  | done o, _ => k o
  | coin _ μ nx, tb => μ.E fun i => paid m k (nx i) tb
  | ask q nx, tb => (tb q.1).elim
      ((1 - O.γ q) * (fl q).E (fun a => paid m k (nx (some a.1, a.2)) (Function.update tb q.1 (some (some a.1, a.2)))) +
        O.γ q * (O.law q).E (fun a => paid m k (nx (none, a)) (Function.update tb q.1 (some (none, a)))) + m)
      fun a => paid m k (nx a) tb
  | peek q nx, tb => paid m k (nx (tb q).isSome) tb
def PaidT (m : ℝ) (k : Out → ℝ) (v : ℝ) (c : Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × Out) : Prop :=
  (Tree.law O c.1).E (fun H => k (c.2 H).2 + m * c.1.nq H) = v
theorem paid_tree (m k) (p : Prog Q Md Ans Gb Out) : ∀ tb, PaidT O m k (paid O fl m k p tb) (tree fl p tb) := by
  induction p with
  | done o => exact fun tb => (Law.E_const _ (k o + m * (0 : ℕ))).trans (by simp [paid])
  | peek q nx ih => exact fun tb => ih _ tb
  | coin n μ nx ih => exact fun tb => (Tree.E_coin _ _).trans (sum_congr rfl fun i _ => congrArg _ (ih i tb))
  | ask q nx ih =>
    intro tb
    show PaidT O m k (Option.elim (tb q.1) _ _) (Option.elim (tb q.1) _ _)
    cases tb q.1 with
    | some a => exact ih a tb
    | none =>
      have s : ∀ a tb, (Tree.law O (tree fl (nx a) tb).1).E (fun H => k ((tree fl (nx a) tb).2 H).2 +
          m * ((tree fl (nx a) tb).1.nq H + 1 : ℕ)) = paid O fl m k (nx a) tb + m := fun a tb => by
        rw [← ih a tb, ← Law.E_const (Tree.law O (tree fl (nx a) tb).1) m, ← Law.E_add, Law.E_const]
        exact Law.E_congr _ fun _ => by push_cast; ring
      refine (Tree.E_sample _ _).trans ((congrArg₂ _ (congrArg _ ((Tree.E_coin _ _).trans ((sum_congr rfl fun i _ =>
        congrArg _ (s _ _)).trans (Law.E_map _ _ _)))) (congrArg _ (sum_congr rfl fun a _ => congrArg _ (s _ _)))).trans ?_)
      simp only [failed, Equiv.symm_apply_apply, Option.elim_none]
      rw [Law.E_add, Law.E_const, ← Law.E, Law.E_add, Law.E_const]
      simp only [Prod.map, id]
      ring
theorem paid_ask {m k q} {nx : _ → Prog Q Md Ans Gb Out} {b : ℝ} (m0 : 0 ≤ m) (h : ∀ a tb, paid O fl m k (nx a) tb ≤ b) (tb) :
    paid O fl m k (ask q nx) tb ≤ b + m := by
  rw [paid]
  cases tb q.1 with
  | some a => exact (h _ _).trans (le_add_of_nonneg_right m0)
  | none => exact add_le_add ((add_le_add (mul_le_mul_of_nonneg_left (Law.E_le _ fun _ => h _ _) (sub_nonneg.mpr (O.γ1 q)))
      (mul_le_mul_of_nonneg_left (Law.E_le _ fun _ => h _ _) (O.γ0 q))).trans_eq (by ring)) le_rfl
end Prog
namespace Wires
variable {A Pos Col Str R : Type} [Fintype A] [Inhabited Col] (V : Wires A Pos Col Str)
/-- The program answers new calls to G' by fresh draws, makes at most n calls to G and G' on any path, and ends with fin on the
table of G'. It may program G. -/
inductive Lazy (fin : V.Tab → Out → Prop) : Prog Q Md Ans Gb Out → V.Tab → ℕ → Prop
  | done {o ts n} : fin ts o → Lazy fin (.done o) ts n
  | coin {k μ nx ts n} : (∀ i, Lazy fin (nx i) ts n) → Lazy fin (.coin k μ nx) ts n
  | ask {q nx ts n n'} : n < n' → (∀ a, Lazy fin (nx a) ts n) → Lazy fin (.ask q nx) ts n'
  | peek {q nx ts n} : (∀ a, Lazy fin (nx a) ts n) → Lazy fin (.peek q nx) ts n
  | call {nx ts n n'} (w) : ts w = none → n < n' → (∀ a, Lazy fin (nx a) (Function.update ts w (some a)) n) →
      Lazy fin (.draw V.ν nx) ts n'
variable {V} {π : PolyMultLevels.Iop Pos Col R} {f : π.Format Str A} {ε m M : ℝ} {good : R × List (Pos → Col) → Prop} {K : Out → Prop}
theorem Lazy.mono {fin} {p : Prog Q Md Ans Gb Out} {ts n} (h : V.Lazy fin p ts n) : ∀ {n'}, n ≤ n' → V.Lazy fin p ts n' := by
  induction h with
  | done x => exact fun _ => .done x
  | coin _ ih => exact fun le => .coin fun i => ih i le
  | ask lt h => exact fun le => .ask (lt.trans_le le) h
  | peek _ ih => exact fun le => .peek fun i => ih i le
  | call w x lt h => exact fun le => .call w x (lt.trans_le le) h
theorem Lazy.paid (e0 : 0 ≤ ε) (m0 : 0 ≤ m) (eM : ε ≤ M) (mM : m ≤ M) {p : Prog Q Md Ans Gb Out} {ts n}
    (h : V.Lazy (fun ts o => K o → ∃ r rs, V.Holds π f ts r rs ∧ ¬ good (r, rs.map (V.desc ts))) p ts n) : ∀ tb seen,
    p.paid O fl m (fun o => ind (K o)) tb ≤ ind (¬ V.Inv π f ε good seen ts) +
      (n * M + (n * seen.length + 2 * n ^ 2 + n) / Fintype.card V.Lab) := by
  have M0 := m0.trans mM
  have up : ∀ {n n' : ℕ} (s : ℕ), n < n' → (n * M + (n * (s + 4) + 2 * n ^ 2 + n) / Fintype.card V.Lab + (M + (s + 3) / Fintype.card V.Lab) : ℝ) ≤
      n' * M + (n' * s + 2 * n' ^ 2 + n') / Fintype.card V.Lab := fun {n n'} s lt => by
    have : (n + 1 : ℝ) ≤ n' := by exact_mod_cast lt
    refine le_trans (le_of_eq ?_) (show (n + 1 : ℝ) * M + ((n + 1) * s + 2 * (n + 1) ^ 2 + (n + 1)) / Fintype.card V.Lab ≤ _ by gcongr)
    ring
  induction h with
  | done x => exact fun _ _ => (ind_mono fun k i => (x k).elim fun _ ⟨_, y, z⟩ => z (i.sound y)).trans (le_add_of_nonneg_right (by positivity))
  | coin _ ih => exact fun _ _ => Law.E_le _ fun i => ih i _ _
  | peek _ ih => exact fun _ _ => ih _ _ _
  | @ask _ _ _ n _ lt _ ih =>
    refine fun tb seen => (Prog.paid_ask O fl m0 (fun a tb => ih a tb seen) tb).trans ((add_assoc _ _ _).trans_le
      (add_le_add le_rfl (le_trans (add_le_add ?_ (mM.trans (le_add_of_nonneg_right (by positivity)))) (up seen.length lt))))
    gcongr; linarith
  | @call nx ts n _ w nw lt _ ih =>
    intro tb seen
    have l : ((V.flds w ++ seen).length : ℝ) ≤ seen.length + 3 := by
      have := V.three w
      exact_mod_cast (by rw [List.length_append]; omega : (V.flds w ++ seen).length ≤ seen.length + 3)
    have e : (Prog.draw V.ν nx).paid O fl m (fun o => ind (K o)) tb ≤ V.ν.P (fun a => ¬ V.Inv π f ε good (V.lab a :: (V.flds w ++ seen))
        (Function.update ts w (some a))) + (n * M + (n * (seen.length + 4) + 2 * n ^ 2 + n) / Fintype.card V.Lab) := by
      simp only [Prog.draw, Prog.paid, Law.E_map, Equiv.symm_apply_apply]
      refine (Law.E_mono _ fun a => (ih a tb (V.lab a :: (V.flds w ++ seen))).trans (add_le_add le_rfl
        (?_ : _ ≤ n * M + (n * (seen.length + 4) + 2 * n ^ 2 + n) / (Fintype.card V.Lab : ℝ)))).trans_eq
        ((Law.E_add _ _ _).trans (congrArg _ (Law.E_const _ _)))
      have : ((V.lab a :: (V.flds w ++ seen)).length : ℝ) ≤ seen.length + 4 := by rw [List.length_cons]; push_cast; linarith
      gcongr
    refine e.trans (le_trans ?_ (add_le_add le_rfl (up seen.length lt)))
    by_cases i : V.Inv π f ε good seen ts
    · rw [ind_neg (not_not.mpr i), zero_add, add_comm]
      exact add_le_add le_rfl ((i.fresh e0 nw).trans (by gcongr))
    · rw [ind_pos i]
      exact add_le_add (Law.P_le_one _ _) (le_add_of_nonneg_right (by positivity))
/-- **κ inside the maximum.** The chance of K plus m times the mean number of queries to G. -/
theorem Lazy.bound (e0 : 0 ≤ ε) (m0 : 0 ≤ m) (safe : Safe V.ν ε good π f []) {p : Prog Q Md Ans Gb Out} {n}
    (h : V.Lazy (fun ts o => K o → ∃ r rs, V.Holds π f ts r rs ∧ ¬ good (r, rs.map (V.desc ts))) p (fun _ => none) n) (tb) :
    (Tree.law O (p.tree fl tb).1).P (fun H => K ((p.tree fl tb).2 H).2) + m * (Tree.law O (p.tree fl tb).1).E (fun H => (p.tree fl tb).1.nq H) ≤
      n * max m ε + 2 * (n + 1) ^ 2 / Fintype.card V.Lab := by
  have := (Prog.paid_tree O fl m _ p tb).trans_le (h.paid O fl e0 m0 (le_max_right m ε) (le_max_left m ε) tb [])
  rw [Law.E_add, Law.E_mul, ind_neg (not_not.mpr (start safe)), zero_add] at this
  refine this.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
  have := n.cast_nonneg (α := ℝ)
  simp only [List.length_nil, Nat.cast_zero]
  nlinarith
end Wires
end LoggedLedger
