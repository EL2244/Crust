import Validator.Statement
/-! What V reads of G; the game on whole calls. -/
open Classical
namespace ByteValidator
noncomputable section
/-- First calls of the roles that gave pid, bd, hm, pm, ty, aty; calls of the kinds that gave f0, fd. -/
def SetUp (p : Pt) : Prop := if p[0]! < 32 then p[1]! % 2 = 1 ∧ (p.drop 20).take 5 ∈
  ["c.pid", "br   ", "hm   ", "pm   ", "id   ", "ty a "].map (·.toList.map (Fin.ofNat 256 ·.toNat)) else p[5]!.1 ∈ [7, 8, 23, 24, 40]
/-- V reads only blocks that are real calls, and no point of SetUp. -/
def Reals (V : Validator) : Prop := ∀ c files r (g g' : Log) bs,
  (∀ p (j : Fin 512), ¬ SetUp p → j < blocks p → (g p).map (· j) = (g' p).map (· j)) → V.run c files r g bs = V.run c files r g' bs
/-- Let all calls of the set-up, later calls of its chains too, have any given answers g0 (c, files and the program may depend on
them): V's result is the report of the game, unless a new digest meets a link of g0. -/
def Given (V : Validator) : Prop := ∀ c files (g0 : List (Pt × Ans)) A (T N : ℕ), (∀ z ∈ g0, SetUp z.1 ∨ z.1[0]! < 32 ∧ z.1[1]! % 2 = 0) →
  chance V c files A T N (fun Γ ω _ => V.run Γ.c Γ.files Γ.r (fun p => (g0.lookup p).or (Γ.G ω T p)) (Γ.A.blocks (.ofFn ω)) ≠ Γ.report ω) ≤
    g0.length * T / 2 ^ 256
instance : Fintype (Wd 128) := inferInstanceAs (Fintype (List.Vector Byte 128))
/-- A program that calls G on 128 bytes and hears 64. -/
structure Caller where
  ask : List (Wd 64) → Wd 128
  blocks : List (Wd 64) → List Str
  claims : List (Wd 64) → List Note
/-- The point and block of a call (one, by Apart); other strings are their own points. -/
def spot (x : Wd 128) : Pt × Fin 512 := if h : ∃ z : Pt × Fin 512, z.2 < blocks z.1 ∧ call z.1 z.2 = x then h.choose else (x, 0)
variable (B : Caller) (G : Wd 128 → Wd 64)
/-- B on points: it asks the point of each call and hears its block of the first answer there. -/
def Caller.hear (l : List Ans) : List (Wd 64) × Log := l.foldl (fun s a => let z := spot (B.ask s.1); let y := (s.2 z.1).getD a
  (s.1 ++ [y z.2], fun p => if z.1 = p then some y else s.2 p)) ([], fun _ => none)
def Caller.adv : Adv := ⟨fun l => (spot (B.ask (B.hear l).1)).1, fun l => B.blocks (B.hear l).1, fun l => B.claims (B.hear l).1⟩
/-- B on a function G: what it hears in n calls; G at the points that it touched. -/
def Caller.got (n : ℕ) : List (Wd 64) := (fun l => l ++ [G (B.ask l)])^[n] []
def Caller.log (T : ℕ) : Log := fun p => if ∃ n < T, (spot (B.ask (B.got G n))).1 = p then
  some fun j => G ⟨(call p j ++ zero 128).take 128, by simp [zero]⟩ else none
/-- With G uniform on all calls, B breaks V as often as B.adv does in the game of the statement. V on all of G
is treated in Serial and Whole. -/
def Calls (V : Validator) : Prop := ∀ c files (B : Coin → Caller) T N, broken V c files (fun r => (B r).adv) T N =
  Pr fun x : Coin × (Wd 128 → Wd 64) => let l := (B x.1).got x.2 T; let bs := (B x.1).blocks l; let cl := (B x.1).claims l
    V.run c files x.1 ((B x.1).log x.2 T) bs ≠ none ∧ ∀ ch ∈ parse c bs, (∀ o ∈ cl, o.Fits) ∧ (ch.Sup c cl ∨ ch.Dbl c cl)
end
end ByteValidator
