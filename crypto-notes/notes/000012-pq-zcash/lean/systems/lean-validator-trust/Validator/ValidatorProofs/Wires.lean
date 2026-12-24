import Extraction.Basic
import PolyMultipliers.LevelsAsOracleProofs
/-! The seals' oracle G'. Calls hold digests; a format says how a round and a column are read
by following them. The extraction proof in the random-oracle model, for such formats, with no label. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems PolyMultLevels.Iop
def Bij {W L : Type} (g : W → L → Prop) : Prop := (∀ w k k', g w k → g w k' → k = k') ∧ ∀ w w' k, g w k → g w' k → w = w'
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
end ByteValidator
