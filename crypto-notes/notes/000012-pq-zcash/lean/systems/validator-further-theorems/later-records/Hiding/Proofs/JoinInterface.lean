import Hiding.HidingStatement
import Hiding.Proofs.SetBlocks
import Hiding.Proofs.LaxInterface
/-! What the join takes; the last clause of Hides follows from these. -/
open Classical
namespace ByteValidator
open _root_.ByteValidator.Core
instance : Inhabited Lot := ⟨⟨default, default, default, default, default, default⟩⟩
variable {W : Warden} (B : Prover W.Files)
/-- The seven coins that a lot names are all admitted. -/
def Lot.Plain (L : Lot) (fl : W.Files) (x : Stmt) : Prop := let rd := fun a : Ans => a.out 32704 1; ∀ n < 7, B.plain fl x
  (((List.finRange 7).take (n + 1)).foldl (fun l i => l ++ [rd (L.ans i (if B.plain fl x (l ++ [rd (L.ans i 0)]) then 0 else 1))]) [])
def Guard (n : ℕ) (c : Cfg) (fl : W.Files) (J : List Grp) : Prop := Formed B c fl J ∧ (n < 4 → ∀ y ∈ J, RelFull c (W.hm fl) y.x y.po y.w y.s y.z)
def approval {α : Type} (n : ℕ) (h : Str) (q : Req 1) (z pc : Str) (L : Luck) : (List Str → Q α) → Q α := if n < 3 then press (W.dev h) (n + 2) h z [] (vk z) L q
  else press (W.dev h) 5 (.zipWith (· ^^^ ·) pc (lk [] (zero 32) [])) [] [] [1] L {q with k := ⟨zero 32, rfl⟩}
def RareZ : Prop := ∀ c fl J, Formed B c fl J → (U Lot).P (fun L => ¬ L.Plain B fl ((J.map (·.x)).headD default)) ≤ 1 / 2 ^ 201
/-- Modes 2 and 3 are the same tree, after a bijection of coins. -/
def Same23 : Prop := (∀ c fl J, Guard B 2 c fl J → ∃ e : Lot ≃ Lot, ∀ L : Lot, L.Plain B fl ((J.map (·.x)).headD default) →
    release B 2 c fl L J .done = release B 3 c fl (e L) J .done) ∧ ∀ fl q (z : Wd 32) (pc : Wd 112), B.ok fl [] → pc = lk (W.hm fl) q.k (vk z) →
  ∃ e : Luck ≃ Luck, ∀ L, approval (W := W) 2 (W.hm fl) q z pc L .done = approval (W := W) 3 (W.hm fl) q z pc (e L) .done
/-- t ends in y on the log g, and each answer that was to be set is set. -/
def Q.Ran {α : Type} (g : Log) (y : α) : Q α → Prop
  | .done a => a = y
  | .ask p n k => ∃ a, g p = some a ∧ (∀ m ∈ n, (m.u = 1 → Play.clear p a = a) → a = mix m.put a) ∧ (k a).Ran g y
/-- The tests after a release, after an approval (as in Hg.play). -/
noncomputable def ckG (fl : W.Files) (J : List Grp) (y : List Str) : List (Pg 0 Bool) := (.out (y != []) :: J.zipIdx.map fun (z, i) => (B.pack fl (J.map fun y => (y.x, y.po)) y i).bind fun b =>
        if le 1808 z.po <+: b.2.drop 32 then B.check fl {z.x with stub := b.1} b.2 else .out false)
def ckA (fl : W.Files) (q : Req 1) (pc : Str) (y : List Str) : List (Pg 0 Bool) := [(B.wire fl q.ty q.m q.g pc y).bind (B.chap fl q.ty q.m q.g pc)]
/-- For n = 1 and 4: what is released passes. -/
def Pass (n : ℕ) : Prop := (∀ c fl J L g y, Guard B n c fl J → (∃ d, let x := (J.map (·.x)).headD default; dig g 1 rNx x.pre = some (x.nx, d)) →
    (release B n c fl L J .done).Ran g y → y ≠ [] → ∀ t ∈ ckG B fl J y, false ∉ (t.play (·.u.elim0) .done).run g) ∧
  ∀ fl q (z : Wd 32) (pc : Wd 112) L g y, B.ok fl [] → (n < 4 → pc = lk (W.hm fl) q.k (vk z)) → (approval (W := W) n (W.hm fl) q z pc L .done).Ran g y →
    ∀ t ∈ ckA B fl q pc y, false ∉ (t.play (·.u.elim0) .done).run g
/-! The game as a machine on raw cells. -/
def cZ (p : Pt) (m : Mark) (a : Ans) : Prop := m.u = 1 → Play.clear p a = a
noncomputable abbrev goZ {α : Type} : Ms α → Ans → Ms α := MarkedBlocks.go cZ (·.put)
abbrev NewZ {α : Type} : List Ans → Ms α → Prop := MarkedBlocks.New cZ (·.put) (·.u < 2)
variable (Z : Hg W.Files (Cfg × W.Files × (Coin → Hg W.Files Bundle))) (T R n : ℕ)
noncomputable def Hg.top (σ : ℕ → Option (Lot × Luck)) (r : Coin) : Q (Out B.V) :=
  .ask [] none fun _ => Z.play B n σ (fun y => (y.2.2 r).play B n σ fun o _ => .done ⟨y.1, y.2.1, o.1, ⟨[], [], [], [], []⟩⟩) 0
noncomputable def Hg.pr (E : List Ans → Ms (Out B.V) → Prop) : ℝ := (U Coin).E fun r => (U (Fin R → Lot × Luck)).E fun σ =>
  (U (Tape T)).P fun ω => E (.ofFn ω) (Z.top B n ((List.ofFn σ)[·]?) r).init
/-- From RareZ and Pass n (0 < n); from RareZ and Same23. -/
def FailsLe : Prop := ∀ Z T R, Hg.pr B Z T R n (fun l s => NewZ l s ∧ ∃ z ∈ (l.foldl goZ s).ms, z.2.u = 3) ≤ R / 2 ^ 200
def HopSim : Prop := ∀ Z T R (F : Option (Out B.V) → Prop), let p := (Hg.pr B Z T R · fun l s => F (l.foldl goZ s).t.out); p 2 ≤ p 3 + R / 2 ^ 200
end ByteValidator
