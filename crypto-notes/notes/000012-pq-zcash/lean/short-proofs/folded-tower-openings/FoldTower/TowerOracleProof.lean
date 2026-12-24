import FoldTower.TowerProtocol
/-! # The tower as an oracle proof (`Iop`): the verifier reads columns at the points only -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F Pos Col : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [Inhabited Col]

/-- Where a point sits and how a stored string is parsed (cosets, erasures read as zero, and so on). -/
structure Read (lv : Level B F) (Pos Col : Type) where
  pos : lv.Dom → Pos
  parse : Col → lv.W

/-- Decision, and the extractor as a function of all oracles. -/
abbrev Res (Pos Col Wit : Type) := Prop × (List (Pos → Col) → Option Wit)

namespace Read
variable {lv : Level B F} (ρ : Read lv Pos Col) {St O : Type}

def commit (U : Pos → Col) (ξ : lv.Ξ) (m : (Fin lv.τ → F) × (Fin lv.τ → F) × St) : lv.Commit :=
  ⟨fun x => ρ.parse (U (ρ.pos x)), ξ, m.1, m.2.1⟩

/-- `p` with the word folded from the columns `U`. -/
def hand (y : Fin (lv.r + 1) → F) (p : lv.Hand) (U : Pos → Col) : lv.Hand :=
  { p with word := fun x => foldAll lv.lag y (ρ.parse (U (ρ.pos x))).1 }

/-- `Level.proto`; the oracle has number `j`. -/
noncomputable def level (j : ℕ)
    (ι : lv.Ξ → (Fin lv.τ → F) × (Fin lv.τ → F) × St → Iop Pos Col (Out F lv.Row lv.τ (lv.r + 1)))
    (next : (Fin (lv.r + 1) → F) → lv.Hand → Iop Pos Col (Res Pos Col lv.Row)) :
    Iop Pos Col ((lv.Ξ × (Fin lv.τ → F) × (Fin lv.τ → F) × St) × Res Pos Col lv.Table) :=
  .commit <| .coin lv.η lv.Ξ fun ξ => .send _ fun m => (ι ξ m).bind fun o =>
    (next o.y ((ρ.commit default ξ m).hand o)).bind fun o' => .done ((ξ, m), o.ok ∧ o'.1, fun Us =>
      let cm := ρ.commit (Us[j]?.getD default) ξ m
      (o'.2 Us).map (cm.extract (cm.hand o)))

/-- `Hand.points`, with the columns of oracle `j` read at the points. -/
noncomputable def points {e : ℕ} (j : ℕ) (y : Fin (lv.r + 1) → F) (p : lv.Hand) (L : ℕ)
    (M : Merger F (lv.Eqs e)) (ζ u : F) (K : lv.Side → F → Proto O) : Iop Pos Col O :=
  .coin (ptsErr (Fintype.card F) lv.n lv.A lv.t L M.m) (lv.Q × M.Γ) fun c =>
    (Iop.readAll j (List.ofFn fun i => ρ.pos (lv.pts c.1 i))).bind fun cols => .lift <|
      K (lv.note p.note p.y p.zc ζ c.1 e (M.cf c.2), fun g => p.w g + ∑ i, M.cf c.2 i * p.lhs ζ c.1 g i)
        (p.cl + ∑ i, M.cf c.2 i * (ρ.hand y p cols).rhs u c.1 i)
end Read

/-- An oracle proof about the row that is handed down: reading rule, number of the oracle, folds, claim. -/
abbrev Ending (lv : Level B F) (Pos Col : Type) :=
  Read lv Pos Col → ℕ → (Fin (lv.r + 1) → F) → lv.Hand → Iop Pos Col (Res Pos Col lv.Row)

/-- Off bad sets it keeps the oracles so far, and acceptance gives a valid row. -/
def Ending.Knows {lv : Level B F} (ι : Ending lv Pos Col) : Prop :=
  ∀ ρ Us U y p, ((ι ρ (List.length Us) y p).toProto (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧
    (o.1.1 → ∃ g ∈ o.1.2 o.2, (ρ.hand y p U).Valid g)

def Ending.Passes {lv : Level B F} (ι : Ending lv Pos Col) : Prop :=
  ∀ ρ Us U y p g, (ρ.hand y p U).Perfect g →
    ((ι ρ (List.length Us) y p).toProto (Us ++ [U])).Complete fun o => o.1.1

/-- Every word of columns in the format can be stored. -/
def Read.Onto {lv : Level B F} (ρ : Read lv Pos Col) : Prop :=
  ∀ V : lv.Dom → lv.W, ∃ U : Pos → Col, (fun x => ρ.parse (U (ρ.pos x))) = V

/-- Reading rules for all later levels; another ending comes as an oracle proof. -/
def Tower.Reads (Pos Col : Type) [Inhabited Col] : {lv : Level B F} → Tower lv → Type 1
  | _, .clear .. => PUnit
  | _, .step lv' _ _ _ rest => Read lv' Pos Col × Reads Pos Col rest
  | lv, .other _ => {ι : Ending lv Pos Col // ι.Knows}

def Tower.Onto : {lv : Level B F} → (T : Tower lv) → T.Reads Pos Col → Prop
  | _, .clear .., _ => True
  | _, .step _ _ _ _ rest, rs => rs.1.Onto ∧ Onto rest rs.2
  | _, .other _, rs => rs.1.Passes

/-- `Tower.after` as an oracle proof. -/
noncomputable def Tower.iop : {lv : Level B F} → (T : Tower lv) → T.Reads Pos Col → Ending lv Pos Col
  | lv, .clear M lag N lay wt, _, ρ, j, y, p => .send lv.Row fun g =>
      (ρ.points j y p 1 M 0 0 fun w cl =>
        (Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0 ![] ![]).bind fun o =>
        .done (o.w (foldAll lag o.y (lay g)) = o.cl, fun _ => some g)
  | lv, .step lv' M lay wt rest, rs, ρ, j, y, p =>
      (rs.1.level (St := Unit) (j + 1) (fun ξ m =>
        let test := fun ζ u => ρ.points j y p lv'.L M ζ u fun w cl =>
          (Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1 (wt w) cl
            (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).run lv'.ε
              (fun i => (lv'.z ξ i).1) m.1
        if 1 < lv'.L then .coin (zetaErr (Fintype.card F) lv.k lv'.L) F fun ζ => .send F (test ζ)
        else test 0 0) (iop rest rs.2 rs.1 (j + 1))).bind fun o =>
        .done (o.2.1, fun Us => (o.2.2 Us).map (Function.invFun lay))
  | _, .other _, rs, ρ, j, y, p => rs.1 ρ j y p

section Whole
variable {Pre St : Type} {lv : Level B F} {T : Tower lv}

/-- A first message `u`, then the tower; `π` reads no oracle. -/
noncomputable def towerIop
    (π : Pre → lv.Ξ → (Fin lv.τ → F) × (Fin lv.τ → F) × St → Inner F lv.Row lv.τ (lv.r + 1))
    (ρ : Pre → Read lv Pos Col) (rs : Pre → T.Reads Pos Col) :
    Iop Pos Col (Pre × (lv.Ξ × (Fin lv.τ → F) × (Fin lv.τ → F) × St) × Res Pos Col lv.Table) :=
  .send Pre fun u => ((ρ u).level 0 (fun ξ m => .lift (((π u ξ m).times lv.L).run lv.ε
    (fun p => (lv.z ξ p).1) m.1)) (T.iop (rs u) (ρ u) 0)).bind fun o => .done (u, o)

/-- Lists of at most L tables in the format, each fitting the first oracle on a - j points. -/
def Level.IsList (lv : Level B F) (Λ : lv.Commit → Finset lv.Table) : Prop :=
  ∀ cm, #(Λ cm) ≤ lv.L ∧ ∀ f ∈ Λ cm, lv.InFormat lv.W f ∧ lv.a - lv.j ≤ #(lv.fit f fun x => cm.U x)

/-- If the verifier accepts, the extractor finds a witness in the oracles. -/
def Extracts (Wit : Pre → lv.Commit × St → lv.Table → Prop) (ρ : Pre → Read lv Pos Col) :
    (Pre × (lv.Ξ × (Fin lv.τ → F) × (Fin lv.τ → F) × St) × Res Pos Col lv.Table) × List (Pos → Col) → Prop
  | ((u, (ξ, m), acc, ex), Us) =>
    acc → ∃ f ∈ ex Us, Wit u ((ρ u).commit (Us[0]?.getD default) ξ m, m.2.2) f
end Whole

/-- The array `f` as a table of polynomials: entry `j` sits in cell `idx j`. -/
noncomputable def embed {B₀ J : Type} [Field B₀] [Algebra B₀ F] [Fintype J] {H N : ℕ}
    (idx : J → Fin N → Bool) (f : Table B₀ J H) : Tab N F[X] :=
  fun b => ∑ j, if idx j = b then (f j : B₀[X]).map (algebraMap B₀ F) else 0
end FoldTowerTests
