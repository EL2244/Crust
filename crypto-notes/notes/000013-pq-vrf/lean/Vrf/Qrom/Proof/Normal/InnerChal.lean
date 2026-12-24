import Vrf.Qrom.Proof.Normal.InnerRows
/-! # The challenger of prediction with checks, on fixed tables -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q In Aux Out Proof Leak SK α : Type} {R : Q → Type} {n : ℕ}

abbrev Ask (n : ℕ) (In Aux Out : Type) := Asks (Fin n × In) (UserAct In Aux n) ((Empty ⊕ Fin n × In) ⊕ Bool × (Fin n × In) × Out)
abbrev Handed (Out Proof Leak SK : Type) : Ask n In Aux Out → Type :=
  Asks.Reply Out (UserAct.Ans Proof Leak SK) (Two (Two (fun _ => Unit) fun _ => Bool) fun _ => Bool)
/-- A mark names an entry, or all entries of a user. -/
abbrev Marks (n : ℕ) (In : Type) := List (Fin n × Option In)
def Hit (l : Marks n In) (e : Fin n × In) : Prop := (e.1, some e.2) ∈ l ∨ (e.1, none) ∈ l
def note (b : Bool) (c : α) (l : List α) : List α := if b then c :: l else l
theorem mem_note {b : Bool} {c a : α} {l : List α} : a ∈ note b c l ↔ (b ∧ a = c) ∨ a ∈ l := by cases b <;> simp [note]
/-- The keys, the marks of open entries, and the marks of entries that are not fresh. -/
abbrev Desk (n : ℕ) (In SK : Type) := (Fin n → SK × SK) × Marks n In × Marks n In
structure Rules (n : ℕ) (In Aux Out Proof Leak SK : Type) where
  (val : Fin n → SK → In → Option Out) (prove : Fin n → SK → In → Aux → PMF ((Option Proof × Leak) × SK)) (corrupt asked : Bool)
variable (ρ : Rules n In Aux Out Proof Leak SK)
def Rules.at (s : Desk n In SK) (e : Fin n × In) : Option Out := ρ.val e.1 (s.1 e.1).1 e.2
def Rules.answer : (c : Ask n In Aux Out) → Desk n In SK → PMF (Handed Out Proof Leak SK c × Desk n In SK)
  | .output e, s => .pure (ρ.at s e, s.1, s.2.1, (e.1, some e.2) :: s.2.2)
  | .act (.prove i x a), s => (ρ.prove i (s.1 i).2 x a).map fun r => (r.1, update s.1 i ((s.1 i).1, r.2),
      note (r.1.1.isSome || ρ.asked) (i, some x) s.2.1, note (r.1.1.isSome || ρ.asked) (i, some x) s.2.2)
  | .act (.corrupt i), s => .pure (if ρ.corrupt then some (s.1 i).2 else none, s.1, note ρ.corrupt (i, none) s.2.1, note ρ.corrupt (i, none) s.2.2)
  | .peek (.inl (.inl p)), _ => p.elim
  | .peek (.inl (.inr e)), s => .pure ((ρ.at s e).isSome, s)
  | .peek (.inr c), s => .pure (decide (ρ.at s c.2.1 = some c.2.2 ∧ (c.1 ∨ Hit s.2.1 c.2.1)), s)
def Rules.host (g : (x : Q) → R x) : (c : Q ⊕ Ask n In Aux Out) → Desk n In SK → PMF (Two R (Handed Out Proof Leak SK) c × Desk n In SK)
  | .inl x, s => .pure (g x, s)
  | .inr c, s => ρ.answer c s
def Rules.Wins (y : Option ((Fin n × In) × Out) × Desk n In SK) : Prop := ∃ e ∈ y.1, ¬ Hit y.2.2.2 e.1 ∧ ρ.at y.2 e.1 = some e.2
def opening {K : Type} (k : Fin n → K × SK) : Desk n In SK := (fun i => ((k i).2, (k i).2), [], [])

/-! ## The game of a scheme -/
def markOf : UserAct In Aux n × Bool → Option (Fin n × Option In)
  | (.prove i x _, b) => if b then some (i, some x) else none
  | (.corrupt i, b) => if b then some (i, none) else none
variable {S : Scheme Q R} {plain : ∀ pk k u, NoDraw (S.eval pk k u)} {corrupt asked : Bool}
theorem opened_iff (l : List (S.Act n × Bool)) (e) :
    System.Opened (S := S.system (S.lasting n corrupt asked)) l e ↔ Hit (l.filterMap markOf) e := by
  have a (i) : (i, none) ∈ l.filterMap markOf ↔ (.corrupt i, true) ∈ l := by
    refine List.mem_filterMap.trans ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨⟨_ | _, _ | _⟩, h, e⟩ <;> simp_all [markOf]
  have b (i x) : (i, some x) ∈ l.filterMap markOf ↔ ∃ a, (.prove i x a, true) ∈ l := by
    refine List.mem_filterMap.trans ⟨?_, fun ⟨_, h⟩ => ⟨_, h, rfl⟩⟩
    rintro ⟨⟨_ | _, _ | _⟩, h, e⟩ <;> simp [markOf] at e
    obtain ⟨rfl, rfl⟩ := e; exact ⟨_, h⟩
  rw [Hit, a, b]
  constructor
  · rintro ⟨l', h, ⟨l'', h', -⟩ | ⟨x, a, h', rfl | h''⟩⟩
    exacts [.inr ((h'.trans h).subset (by simp)), .inl ⟨a, h.subset h'⟩, h''.elim]
  · rintro (⟨a, h⟩ | h)
    · exact ⟨l, List.suffix_rfl, .inr ⟨_, a, h, .inl rfl⟩⟩
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem h
      exact ⟨_, List.suffix_rfl, .inl ⟨t, List.suffix_append .., trivial⟩⟩
variable (plain corrupt asked n) in
abbrev Sys := probed (scheme.valued S (S.lasting n corrupt asked) plain) true
def used : ((c : (Sys n plain corrupt asked).Ask) × (Sys n plain corrupt asked).Reply c) → Option (Fin n × Option S.In)
  | ⟨.output e, _⟩ => some (e.1, some e.2)
  | ⟨.act a, r⟩ => markOf (a, (Sys n plain corrupt asked).done a r)
  | ⟨.peek _, _⟩ => none
theorem fresh_iff (l : (Sys n plain corrupt asked).Log) (e) : System.Fresh l e ↔ ¬ Hit (l.filterMap used) e := by
  have key (m) : m ∈ l.filterMap used ↔ m ∈ (System.acts l).filterMap markOf ∨ ∃ e r, m = (e.1, some e.2) ∧ ⟨.output e, r⟩ ∈ l := by
    simp only [System.acts, List.mem_filterMap]
    constructor
    · rintro ⟨⟨e | a | p, r⟩, h, u⟩
      exacts [.inr ⟨e, r, (Option.some.inj u).symm, h⟩, .inl ⟨_, ⟨_, h, rfl⟩, u⟩, nomatch u]
    · rintro (⟨_, ⟨⟨e | a | p, r⟩, h, v⟩, u⟩ | ⟨e, r, rfl, h⟩)
      exacts [(nomatch v), ⟨_, h, by cases v; exact u⟩, (nomatch v), ⟨_, h, rfl⟩]
  refine (and_congr_left' (not_congr (opened_iff _ e))).trans ?_
  simp only [Hit, key, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, false_and, exists_false, or_false, not_or, not_exists, not_and]
  exact ⟨fun h => ⟨⟨h.1.1, fun e' r u => (Prod.ext u.1 u.2 : e = e') ▸ h.2 r⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, fun r => h.1.2 e r ⟨rfl, rfl⟩⟩⟩
def desk (s : (Sys n plain corrupt asked).State) : Desk n S.In S.SK := (s.2.1.1, s.2.1.2.filterMap markOf, s.2.2.filterMap used)
variable (S corrupt asked) in
def rules (g : (x : Q) → R x) (pk : Fin n → S.PK) : Rules n S.In S.Aux S.Out S.Proof S.Leak S.SK :=
  ⟨fun i k x => Hop.eval g (S.eval (pk i) k x), fun i k x a => fixed g (S.prove (pk i) k x a), corrupt, asked⟩
variable (g : (x : Q) → R x)
theorem host_desk (c) (s : (Sys n plain corrupt asked).State) :
    (fixed g ((Sys n plain corrupt asked).host c s)).map (fun r => (r.1, r.2.1, desk r.2)) =
      ((rules S corrupt asked g s.1).host g c (desk s)).map fun r => (r.1, s.1, r.2) := by
  rcases c with x | e | (⟨i, x, a⟩ | i) | (p | e) | c
  · simp only [System.host, fixed_map, fixed_call, PMF.pure_map, Rules.host]
  · simp only [System.host, fixed_map, Hop.fixed_eval g (plain ..), PMF.pure_map, Rules.host, Rules.answer]; rfl
  · simp only [System.host, fixed_map, PMF.map_comp, Rules.host, Rules.answer]
    congr 1; funext r
    simp only [comp, desk, List.filterMap_cons, used, markOf, rules, note]
    by_cases b : (r.1.1.isSome || asked) = true <;> simp only [b, if_true, Bool.false_eq_true, if_false]
  · simp only [System.host, fixed_map, fixed_pure, PMF.pure_map, Rules.host, Rules.answer]
    cases corrupt <;> rfl
  · exact p.elim
  · simp only [System.host, fixed_map, Hop.fixed_eval g (plain ..), PMF.pure_map, Rules.host, Rules.answer]; rfl
  · simp only [System.host, scheme.valued, fixed_map, Hop.fixed_eval g (plain ..), PMF.pure_map, Rules.host, Rules.answer, true_and, opened_iff]; rfl
theorem run_desk (p : Prog _ (Two R (Sys n plain corrupt asked).Reply) α) (s : (Sys n plain corrupt asked).State) :
    (fixed g (p.serve (Sys n plain corrupt asked).host s)).map (fun r => (r.1, r.2.1, desk r.2)) =
      (lawWith ((rules S corrupt asked g s.1).host g) p (desk s)).map fun r => (r.1, s.1, r.2) := by
  rw [fixed_serve]
  refine (lawWith_abs (fun s => (s.1, desk s)) (h' := fun c u => ((rules S corrupt asked g u.1).host g c u.2).map fun r => (r.1, u.1, r.2))
    (host_desk g) p s).trans (lawWith_abs (s.1, ·) (fun _ _ => rfl) p _).symm
theorem verdict (a) (s : (Sys n plain corrupt asked).State) :
    fixed g (guesses (scheme.valued S (S.lasting n corrupt asked) plain) true a s) = .pure ((rules S corrupt asked g s.1).Wins (a, desk s)) := by
  cases a with
  | none => exact congrArg PMF.pure (by simp [Rules.Wins])
  | some a =>
    simp only [guesses, Option.elim, scheme.valued, fixed_map, Hop.fixed_eval g (plain ..), PMF.pure_map]
    exact congrArg _ (propext ((and_congr_left' (fresh_iff (plain := plain) _ _)).trans (by simp [Rules.Wins, desk, Rules.at, rules])))
/-- The run from given keys to a verdict with a further test of the guess. -/
theorem mean_run (T : Option ((Fin n × S.In) × S.Out) → Prop) (p : Prog _ (Two R (Sys n plain corrupt asked).Reply) _) (k : Fin n → S.PK × S.SK) :
    mean (fixed g (p.serve (Sys n plain corrupt asked).host (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), []) >>= fun r =>
      (· ∧ T r.1) <$> guesses (scheme.valued S (S.lasting n corrupt asked) plain) true r.1 r.2)) ind =
    mean (lawWith ((rules S corrupt asked g fun i => (k i).1).host g) p (opening k)) fun y =>
      ind ((rules S corrupt asked g fun i => (k i).1).Wins y ∧ T y.1) := by
  have := congrArg (mean · fun r => ind ((rules S corrupt asked g r.2.1).Wins (r.1, r.2.2) ∧ T r.1))
    (run_desk g p (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), []))
  simp only [mean_map] at this
  simp only [fixed_seq, fixed_map, verdict, mean_bind, mean_map, mean_pure]
  exact this
theorem game_run (win) (B : (Sys n plain corrupt asked).Player α) : ((Sys n plain corrupt asked).game win).run B () =
    (each n fun _ => S.keygen) >>= fun k => (B fun i => (k i).1).serve (Sys n plain corrupt asked).host
      (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), []) >>= fun r => win r.1 r.2 :=
  (bind_map_left ..).trans ((bind_map_left ..).trans (bind_map_left ..))
end Vrf.Qrom.Normal.Rows
