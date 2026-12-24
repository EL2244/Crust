import WalkingOut.Oracle.WalkExists.FreshStrings
import Shared.Cryptography.ExtraGates.Indist

/-!
# The four games of Definition 10.1

Each condition of a computational walk says that two challenges look alike. We give all challenges one format, so that
one list of circuits serves for all the games.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Forest

/-- The two cases of (Re-randomization), (Step) and (Top). -/
inductive Game
  | remask
  | remaskMoved
  | step
  | top
deriving DecidableEq

instance : Fintype Game := ⟨{.remask, .remaskMoved, .step, .top}, fun g => by cases g <;> simp⟩

/-- A challenge is a move and two strings, with zeros for whatever the game does not show. -/
abbrev Challenge (a s : ℕ) : Type := Str a × Str s × Str s

namespace Game
variable {a s c R T j t S θ : ℕ} {g : Game}

/-- The challenge on the left or the right side of a game at clock `j` and height `t`, from a move `m` and the coins `r`
and `r'`. -/
def challenge (g : Game) (W : WalkMaps a s c) (j t : ℕ) (left : Bool) : Str a × Str c × Str c → Challenge a s :=
  fun (m, r, r') => match g with
  | remask => (0, W.fresh j t r, if left then W.remask j (W.fresh j t r, r') else W.fresh (j + 1) t r')
  | remaskMoved => (m, W.moved j t m r, if left then W.remask j (W.moved j t m r, r') else W.moved (j + 1) t m r')
  | step => (0, W.fresh j t r, if left then W.step j (W.fresh j t r, r') else W.moved (j + 1) t m r')
  | top => (0, 0, if left then W.moved j t m r else W.fresh j t r)

/-- The clocks and heights at which a game is played. -/
def IsPlayed (R T j t : ℕ) : Game → Prop
  | top => 1 ≤ j ∧ j ≤ T ∧ t = R
  | _ => 1 ≤ j ∧ j < T ∧ t ≤ R

theorem IsPlayed.clock_mem (played : g.IsPlayed R T j t) : 1 ≤ j ∧ j ≤ T := by
  cases g <;> simp only [IsPlayed] at played <;> omega

theorem IsPlayed.height_le (played : g.IsPlayed R T j t) : t ≤ R := by
  cases g <;> simp only [IsPlayed] at played <;> omega

/-- The four games are the four conditions. -/
theorem hides {W : WalkMaps a s c} {O : GateSet} {ε : ℝ} (alike : ∀ (g : Game) j t, g.IsPlayed R T j t →
    law (g.challenge W j t true) ≈[O; S, ε] law (g.challenge W j t false)) : W.Hides O R T S ε where
  remask j t first last alive := (alike remask j t ⟨first, last, alive⟩).map_proj IsProj.id.snd
  remaskMoved j t first last _ alive := alike remaskMoved j t ⟨first, last, alive⟩
  step j t first last _ alive := (alike step j t ⟨first, last, alive⟩).map_proj IsProj.id.snd
  top j first last := (alike top j R ⟨first, last, rfl⟩).map_proj IsProj.id.snd.snd

open Shape
variable {P : Shape}

theorem byQueries_childString (j : ℕ) (b : P.Body) (isMove : Bool) (r : Str P.κ) :
    ByQueries answer (CutOff θ) 1 fun x : P.forest.Config => childString x j b isMove r := by
  unfold childString
  split_ifs with early
  · exact (ByQueries.query (O := answer (W := P.forest)) (T := CutOff θ) (q := .inl (⟨j, early⟩, b, isMove, r))
      trivial).map (β := Str P.s) fun ((_, body), _) => body.elim 0 id
  · exact .const _

/-- In the walk on a forest, a challenge takes two queries. Its first string is a child of a root, and its second is a
child of a root or of the first. -/
theorem byQueries_challenge (alive : t ≤ P.R) (left : Bool) (coins : Str P.α × Str P.κ × Str P.κ) :
    ByQueries answer (CutOff θ) 2 fun x : P.forest.Config => g.challenge (Shape.walk x) j t left coins := by
  obtain ⟨m, r, r'⟩ := coins
  have one := byQueries_childString (P := P) (θ := θ)
  have two (shown : Str P.α) (b : P.Body) (parent : Str P.s → P.Body) (isMove : Bool) :=
    (one (j - 1) b false r).bind (g := fun Y x => (shown, Y, childString x j (parent Y) isMove r'))
      fun x => (one ..).map (shown, childString x (j - 1) b false r, ·)
  cases g <;> simp only [challenge, walk_moved alive]
  case top => cases left <;> exact ((one ..).map (0, 0, ·)).mono one_le_two
  all_goals
    cases left
    exacts [two _ _ (fun _ => P.rootAt _) false, two _ _ .inr _]

end Game
end WalkingOut.Oracle
