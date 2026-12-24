import Vrf.Aborts.Proof.Steps
import Vrf.Aborts.Proof.Reset
import Vrf.Qrom.Played
import Vrf.Qrom.Hide
import Quantum.Lift.Proof.Mixture
/-! # The two steps that depend on queries -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Qrom Function
open Quantum.Reset (isAsk)
open scoped ENNReal
variable {Z X Y Req S Vd α : Type} {V : Z → Type} [Fintype Y] [Nonempty Y]
variable (g : Table V) (point : Req → S → X) (shown : Vd → Bool) (U : Part Y Req S Vd)
abbrev free : Call Z X Req → Bool := fun c => !c matches .attempt _
abbrev hashes : Call Z X Req → Bool := (· matches .hash _)

/-! ## Reprogramming -/
def resetK : (c : Call Z X Req) → ℕ → ReprogramMany.Player X (Option S) Y (c.Reply V Y Vd × ℕ)
  | .other z, m => .ret (g z, m)
  | .hash x, m => .ask (.ask x) fun a => .ret (a, m)
  | .attempt r, m => if m < 2 then .ret (U.stop r, 0) else
      .ask (.set ((U.start r).map fun u => ((u.map (point r)).toList, u))) fun z => z.2.elim (.ret (U.stop r, 0)) fun y =>
        .ask (.ask (point r y)) fun a => .draw (U.verdict r y a) fun v => .ret (v.elim (U.stop r, 0) (·, m - 1))
theorem under_reset (b) : under (hostMany b) (resetK g point U) = resetH g point U b := by
  funext c s
  rcases c with z | x | r <;> simp only [under, resetK, resetH, lawWith, hostMany, PMF.pure_map, PMF.map_bind]
  · rfl
  · split
    · exact PMF.pure_map ..
    · simp only [lawWith, hostMany, PMF.map_comp, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext ?_)
      rintro (_ | y)
      · simp [lawWith, PMF.pure_map]
      · simp only [comp, Option.elim, lawWith, hostMany, PMF.map_bind, PMF.pure_map, Option.map, Option.toList]
        refine congrArg _ (funext fun a => congrArg _ (funext fun v => ?_))
        cases v <;> rfl
variable (p : Prog (Call Z X Req) (Call.Reply V Y Vd) α) (E : α → Prop)
def resetP (m : ℕ) : ReprogramMany.Player X (Option S) Y Bool :=
  (fun r => decide (E r.1 ∧ r.2 ≠ 0)) <$> p.serve (resetK g point U) m
theorem chance_reset (b m) : ReprogramMany.chance b (resetP g point U p E m) =
    (mean (lawWith (resetH g point U b) p (m, fun _ => none)) fun r => ind (E r.1 ∧ r.2.1 ≠ 0)).toReal := by
  rw [ReprogramMany.chance, law_many, ← mean_ind_eq, mean_map, resetP, mean_lawWith_map, mean_lawWith_serve, under_reset]
  simp only [decide_eq_true_eq]
omit [Fintype Y] [Nonempty Y] in
theorem own_reset (m) : Law.Own free isAsk (resetK g point U) p m (m - 1) := by
  suffices ∀ n, m - 1 ≤ n → Law.Own free isAsk (resetK g point U) p m n from this _ le_rfl
  induction p generalizing m with
  | ret a => exact fun _ _ => trivial
  | draw d k ih => exact fun n u b _ => ih b m n u
  | ask c k ih =>
    intro n u
    rcases c with z | x | r
    · exact (if_pos rfl).mpr fun a => ih a m n u
    · exact (if_pos rfl).mpr fun a => ih a m n u
    · refine (if_neg (by simp)).mpr ?_
      rw [resetK]
      split
      · exact ih _ _ _ (by simp)
      · refine ⟨by simp [isAsk], ?_⟩
        rintro ⟨l, _ | y⟩
        · exact ih _ _ _ (by simp)
        · refine ⟨by simp [isAsk]; omega, fun a => ?_⟩
          rintro (_ | v) -
          · exact ih _ _ _ (by simp)
          · exact ih _ _ _ (by simp [isAsk]; omega)
variable {point U} in
omit [Fintype Y] [Nonempty Y] in
theorem sets_reset {ε} (sp : U.Spread point ε) (m) : ReprogramMany.Sets ε (resetP g point U p E m) (m - 1) := by
  suffices ∀ n, m - 1 ≤ n → ReprogramMany.Sets ε (resetP g point U p E m) n from this _ le_rfl
  induction p generalizing m with
  | ret a => exact fun _ _ => trivial
  | draw d k ih => exact fun n u b _ => ih b m n u
  | ask c k ih =>
    intro n u
    rcases c with z | x | r
    · exact ih _ m n u
    · exact fun a => ih a m n u
    · change ReprogramMany.Sets ε (((resetK g point U (.attempt r) m).bind _).bind _) n
      rw [resetK]
      split
      · exact ih _ _ _ (by simp)
      · refine ⟨by omega, fun x => le_trans (le_of_eq ?_) (sp r x), ?_⟩
        · rw [← mean_ind_true, mean_map, mean_map]; simp
        rintro ⟨l, _ | y⟩ -
        · exact ih _ _ _ (by simp)
        · rintro a (_ | v) -
          · exact ih _ _ _ (by simp)
          · exact ih _ _ _ (by simp; omega)
variable {p} in
omit [Fintype Y] in
theorem counted_reset {q d h} (c : Counted free hashes 1 q d h p) (n) :
    Counted isAsk isAsk 1 q d (h + n) (resetP g point U p E (n + 1)) := by
  have : ∀ x, Nonempty (Call.Reply (X := X) (Req := Req) V Y Vd x) := fun
    | .other z => ⟨g z⟩ | .hash _ => ‹_› | .attempt r => ⟨U.stop r⟩
  have := around Unit Unit _ _ _ Bool _ _ (fun _ => p) ⟨ℕ, fun _ => .ret ((), n + 1), resetK g point U,
    fun a m => .ret (decide (E a ∧ m ≠ 0))⟩ free hashes isAsk isAsk 1 q d h 1 0 n 0 ((plays ..).2.2.2.1 p c) (by
      rintro (z | x | r) m u
      · exact ⟨.ret (g z), trivial, rfl⟩
      · exact ⟨.ask (.ask x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
      · simp at u) (fun _ => own_reset g point U p (n + 1)) fun _ _ => trivial
  exact (((plays ..).2.2.2.2 _ this).1 ()).mono le_rfl le_rfl le_rfl (by omega)

/-! ## Hiding -/
theorem random_eq : (Env.random fun _ : X => unif Y).answer = readY := by
  funext x T; unfold readY; simp only [Env.random]; cases T x <;> rfl
def lookK (l : Points X Y) (x : X) : Prog X (fun _ => Y) Y := (l.find? (·.1 = x)).elim (call x) fun e => pure e.2
theorem law_look (l : Points X Y) (x T) : lawWith readY (lookK l x) T = look l x T := by
  unfold lookK look
  cases l.find? (·.1 = x)
  exacts [lawWith_call .., rfl]
def hideK (b : Bool) : (c : Call Z X Req) → (Points X Y × ℕ) × Points X Y →
    Prog X (fun _ => Y) (c.Reply V Y Vd × (Points X Y × ℕ) × Points X Y)
  | .other z, s => .ret (g z, s)
  | .hash x, s => (·, s) <$> lookK (cond b s.2 s.1.1) x
  | .attempt r, s => .draw (fresh point U r s.1.2) fun e =>
      .ret ((next shown U r s.1 e).1, (next shown U r s.1 e).2, (e.map (·.2)).toList ++ s.2)
abbrev games (m : ℕ) : Games (Call.Reply (X := X) (Req := Req) V Y Vd) fun _ : X => Y :=
  ⟨_, .ret (([], m), []), hideK g point shown U, fun s c => .ret (∃ x, c = .hash x ∧ Differ s.1.1 s.2 x)⟩
theorem under_games (b) : under readY (hideK g point shown U b) = hideH g point shown U b := by
  funext c s
  rcases c with z | x | r <;>
    simp only [under, hideK, hideH, lawWith, lawWith_map, PMF.pure_map, PMF.map_bind, PMF.map_comp, law_look] <;> rfl
theorem games_ok (m) : (games g point shown U m).Ok free hashes := by
  refine ⟨?_, fun _ _ => trivial, ?_⟩
  · rintro b (z | x | r) s u
    · exact ⟨.ret (g z), trivial, rfl⟩
    · refine ⟨_, ?_, rfl⟩
      unfold lookK
      cases (cond b s.2 s.1.1).find? (·.1 = x)
      exacts [fun _ => trivial, trivial]
    · simp at u
  · rintro t (z | x | r) s u
    · rfl
    · have : ¬ Differ s.1.1 s.2 x := fun v => u.elim (by simp) fun u =>
        (Quantum.Hiding.Game.pure_inj u).mp ⟨x, rfl, v⟩
      simp only [hideK, lookK, cond, not_not.1 this]
    · rfl
theorem serve_watch (m) (s) : p.serve ((games g point shown U m).watch free) (s, False) =
    (fun r => (r.1, r.2, False)) <$> p.serve (hideK g point shown U false) s := by
  refine (serve_abs (·, False) ?_ p s).symm
  rintro (z | x | r) s <;> simp [Games.watch, Prog.ret_seq]
theorem law_games (m : ℕ) (b) {β : Type} (f : α × _ → β) (φ : β → ℝ≥0∞) :
    mean ((Env.random fun _ : X => unif Y).law (f <$> p.serve (hideK g point shown U b) (([], m), []))) φ =
      mean (lawWith (hideH g point shown U b) p ((([], m), []), fun _ => none)) fun r => φ (f (r.1, r.2.1)) := by
  rw [Env.mean_law, random_eq]
  simp only [Env.random, mean_pure, mean_lawWith_map, mean_lawWith_serve, under_games]
variable {point U shown p} in
theorem hide_gap {ε : ℝ} (hε : 0 ≤ ε) (sp : U.Spread point (.ofReal ε)) {hidden : Finset Vd} (hh : ∀ v, ¬ shown v → v ∈ hidden)
    {q d h} (c : Counted free hashes 1 q d h p) (n : ℕ) :
    let P b := (mean (lawWith (hideH g point shown U b) p ((([], n + 1), []), fun _ => none)) fun r =>
      ind (E r.1 ∧ r.2.1.1.2 ≠ 0)).toReal
    |P true - P false| ≤ 2 * √(q * d * (n * (hidden.card * ε))) + h * (n * (hidden.card * ε)) := by
  have main := (hide _ _ _ _ _ (games g point shown U (n + 1)) (.random fun _ => unif Y) p (fun a s => .ret (E a ∧ s.1.2 ≠ 0))
    free hashes 1 q d h (n * (hidden.card * ε)) (by positivity) (Quantum.Lifting.tabled_random _ _) (games_ok ..) (fun P => ?_) c).1.1
  · have ev : (games g point shown U (n + 1)).event (.random fun _ => unif Y) free p = 0 := by
      change (Env.law _ ((fun r => r.2.2) <$> p.serve ((games g point shown U (n + 1)).watch free) (_, False)) True).toReal = 0
      rw [serve_watch, Functor.map_map, ← mean_ind_true, Env.law_map, mean_map]; simp
    have ch (b) := congrArg ENNReal.toReal ((mean_ind_true _).symm.trans (law_games g point shown U p (n + 1) b
      (fun r => E r.1 ∧ r.2.1.2 ≠ 0) ind))
    rw [ev, add_zero, Nat.cast_one, one_mul] at main
    simp only [← ch]
    exact main
  · refine Env.pr_le_ofReal _ (by positivity) ?_
    change Env.law _ ((fun r => free r.1 ∧ hashes r.1 ∧ ¬ r.2.2 ∧ ∃ x, r.1 = .hash x ∧ Differ r.2.1.1.1 r.2.1.2 x) <$>
      P.serve ((games g point shown U (n + 1)).watch free) (_, False)) True ≤ _
    rw [serve_watch, Functor.map_map, ← mean_ind_true]
    refine (law_games ..).trans_le (le_trans (mean_ind_mono _ fun r _ => ?_) ((hidden_le (g := g) sp hh
      (fun | .hash x => some x | _ => none) P [] (n + 1) [] _ (fun _ => False) fun _ u => u rfl).trans ?_))
    · rintro ⟨-, -, -, x, e, u⟩
      exact ⟨x, by rw [e]; rfl, u⟩
    · simp [ENNReal.ofReal_mul]
end Vrf.Aborts
