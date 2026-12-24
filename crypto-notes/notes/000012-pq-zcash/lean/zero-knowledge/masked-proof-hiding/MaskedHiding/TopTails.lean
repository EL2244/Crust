import MaskedHiding.TopFitsColumns
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)
variable [Finite E] [Finite K] {J V : Type} [Finite J] [AddCommGroup V] {Dd : Type} (e : Dd ↪ s.Jn)
  (evJ : J → Pl s → E) (pts : K → J → Prop)

abbrev TM (s : Shape) (E K J : Type) := Words s K × (Pl s → K) × (J → Option ((Ro s → E) × K))
def zT : List K → K
  | [z, _, _] => z
  | [_, z, _, _] => z
  | _ => 0
def tm (w : Words s K) (D : Pl s → K) (col : J → Option ((Ro s → E) × K)) : ℕ → TM s E K J
  | 0 => ((w.1, fun j => if j ∈ Set.range e then 0 else w.2 j), 0, fun _ => none)
  | 1 => ((0, w.2), 0, fun _ => none)
  | 3 => (0, D, fun _ => none)
  | 4 => (0, 0, col)
  | _ => (0, 0, fun _ => none)
def go (cs : List K) : Prop := (3 ≤ cs.length → zT cs ≠ 0 ∧ zT cs ≠ 1) ∧
  T4 c fun t : {j // cs.length = 4 ∧ pts (cs.headD 0) j} => evJ t.1

def tail (h1 : T1a P c) (h2 : T2 c) (h3 : T3 c) : Early P K (TM s E K J) where
  stage cs := if cs.length < 3 then 4 else 5
  co cs := {c with z := zT cs}
  Pt cs := {j // cs.length = 4 ∧ pts (cs.headD 0) j}
  fin _ := inferInstance
  ev _ t := evJ t.1
  Ps cs := cs.length ≤ 4 ∧ go c evJ pts cs
  tests cs h := ⟨fun _ => h.2.2, fun _ => h1, fun _ => T2_TX c h2, fun _ => ⟨h2, h3⟩, fun k => h.2.1 (by
    split_ifs at k <;> omega)⟩
  msg md u x cs := tm e (((pub P c u x, c0 P c u x, cw P c md u x), pins P c u x), d1 P c u x)
    (D2 P c u x (zT cs)) (fun j => if cs.length = 4 ∧ pts (cs.headD 0) j then
      some (fun ρ => opn evJ (tab P u x) ρ j, opnK evJ (piR x) j) else none) cs.length
  rd cs v := ((List.range (cs.length + 1)).map (tm e (wordsOf c v) v.2.2.1 fun j =>
    if h : cs.length = 4 ∧ pts (cs.headD 0) j then some (fun ρ => v.1.2.2.1 ρ ⟨j, h⟩, v.2.2.2 ⟨j, h⟩)
    else none)).reverse
  reads md u x cs h := by
    have d : d1 P c u x = fun j => ∑ ρ, eqw c.zr ρ * Rj c (tab P u x) ρ j + atPin c (piR x) j :=
      funext fun j => by rw [d1, atPin_D1]
    rw [d]
    match cs, h.1 with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
    | [_, _, _, _], _ => rfl

def tailI (h1 : T1a P c) (h2 : T2 c) (h3 : T3 c) (u0 : In) (z1 : K) (τ : Law (V →+ (Ro s → E) × K))
    (ϖ : Law V) : Iop In (Mask s E K) (TM s E K J) K Unit (Fin 4) K J ((Ro s → E) × K) V where
  R := Complete P c
  P := prover P (tail P c e evJ pts h1 h2 h3) evJ (.refl _) none
  Ps y := prover P (tail P c e evJ pts h1 h2 h3) evJ (.refl _) (some (if y ≠ 0 ∧ y ≠ 1 then y else z1)) u0
  n := 4
  s := 2
  opens ms j := ms.head?.bind (·.2.2 j)
  cap _ _ := True
  pass _ _ := True
  go := go c evJ pts
  ps _ := True
  y0 := ⟨0, trivial⟩
  num i := Fin.ofNat _ i
  nxt := id
  key := τ
  salt := ϖ
end Top
end MaskedHiding
