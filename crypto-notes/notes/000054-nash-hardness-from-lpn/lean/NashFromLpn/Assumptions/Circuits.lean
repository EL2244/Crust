import Bridges.ThreeXors.Conclusions
import PathHiding.Netlists
import Shared.Cryptography.Sampling
import ThreeXors.Paper.Translation.Descriptions
import ThreeXors.Statements.GeneralTheorem

/-!
# The obfuscators of Theorem 10.5, written as circuits

In Three XORs, obfuscation and evaluation are run by machines that read a common random string. The algorithm `Setup` draws this
string and outputs circuits for the two machines, with the string wired in.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Bridges PathHiding
open ThreeXors (append)
open ThreeXors.Paper.Description (ptime_flatten)

/-! ## Descriptions -/

section
variable {l s : ℕ}

/-- The two companion papers describe circuits alike, by a truth table for each pair of wires. -/
def tables (c : Description l s) : ThreeXors.Paper.Description l s s := fun i j v w => c (i, j, v, w)

theorem wire_tables (c : Description l s) (x : Str l) (i : Fin (l + s + s)) : (tables c).wire x i = c.wire x i := by
  induction i using WellFoundedLT.induction with | _ i earlier
  rw [ThreeXors.Paper.Description.wire, Description.wire]
  simp only [fun j : Fin i => earlier (j.castLE i.2.le) j.2]
  rfl

/-- A machine reads the tables one after another, as a single string. -/
theorem run_flatten (c : Description l s) : CircuitObfuscation.run (l := l) (t := s) (tables c).flatten = c.run :=
  (tables c).run_flatten.trans (funext₂ fun x _ => wire_tables c x _)

end

/-! ## Machines -/

variable {α : Type} {e : α → Tree}

/-- A machine of Three XORs can be called wherever its running time `2 ^ O(n)` is polynomial. -/
theorem ptime_of_runs {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n a b : ι → ℕ} {f : ∀ i, Str (a i) → Str (b i)}
    (h : Generic.Runs Ok args n (a := a) (b := b) f) (i : α → ι) (ok : ∀ c, Ok (i c)) (hargs : PTime e fun c => args (i c))
    (time : PBound e fun c => 2 ^ n (i c)) (hb : PTime e fun c => b (i c)) {x : ∀ c, Str (a (i c))} (hx : PTime e x) :
    PTime e fun c => f (i c) (x c) := by
  classical
  obtain ⟨M, k, runs⟩ := h
  have finite {X : Type} : ThreeXors.Finite X → Finite X := fun ⟨l, all⟩ => .of_surjective l.get fun a => List.get_of_mem (all a)
  obtain ⟨_, _, _⟩ := M.finite.imp finite (And.imp finite finite)
  have unary {l : α → List ℕ} (hl : PTime e l) : PTime e fun c => (l c).flatMap fun k => List.replicate k true ++ [false] := by
    ptime
  refine (ptime_ofList (y := fun c => toList (f (i c) (x c))) hb ?_).congr fun _ => (ofList_toList _).symm
  refine ptime_of_stackMachine (T := fun c => 2 ^ (k * n (i c))) M.prog M.main M.init M.inp (Bool.injective_iff.2 M.readable)
    ((unary hargs).append (ptime_toList hx)) (time.two_pow_of_le_mul k fun _ => le_rfl) fun c => ?_
  have run := runs (i c) (ok c) (x c)
  rwa [after_eq M, str_eq (x c), str_eq (f (i c) (x c))] at run

/-! ## One obfuscator -/

theorem indist_of_ind {r b S : ℕ} {ε : ℚ} {X Y : Str r → Str b}
    (h : Generic.Ind (Ω := Str r) (Ω' := Str r) (ι := Fin b) (ThreeXors.bits r) X (ThreeXors.bits r) Y S ε) :
    law X ≈[S, ε] law Y := by
  intro A small
  rw [pr_law, pr_law, ← (describes_bits r).prob_eq, ← (describes_bits r).prob_eq, ← Rat.cast_sub, ← Rat.cast_abs, Rat.cast_le]
  exact abs_le'.2 (h (fun x _ => A x) ((hasCircuit_unit_iff A).2 small))

/-- The circuits `C` and `D` compute the two maps of `O`. -/
structure Implements {l s : ℕ} (O : CircuitObfuscation.Obfuscator l s) (C : Netlist (Position l s ⊕ Fin O.coins) (Fin O.len))
    (D : Netlist (Fin O.len ⊕ Fin l) (Fin s)) : Prop where
  obf : ∀ c ρ, C.run (Sum.elim c ρ) = O.obf (append (tables c).flatten ρ)
  eval : ∀ Θ x, D.run (Sum.elim Θ x) = O.eval (append Θ x)

namespace Implements
variable {l s S : ℕ} {ε : ℚ} {O : CircuitObfuscation.Obfuscator l s} {C : Netlist _ _} {D : Netlist _ _} (h : Implements O C D)
include h

theorem correct (keeps : O.Keeps) : (CircuitObfuscator.mk _ _ C D).Correct := fun c ρ => funext fun x =>
  (h.eval _ x).trans <| (congrArg (fun Θ => O.eval (append Θ x)) (h.obf c ρ)).trans <|
    (keeps _ ρ x).trans (congrFun (run_flatten c) x)

theorem hides (secure : Generic.Hides O S ε) : (CircuitObfuscator.mk _ _ C D).Hides S ε := fun c c' same => by
  have obfuscation (c) : law ((CircuitObfuscator.mk _ _ C D).obf c) = _ := law_congr (h.obf c)
  rw [obfuscation, obfuscation]
  exact indist_of_ind (secure _ _ ((run_flatten c).trans (same.trans (run_flatten c').symm)))

end Implements

/-! ## The whole family -/

/-- A scale `m`, and numbers of inputs and gates for which the theorem has an obfuscator at that scale. -/
structure Sizes (m₀ : ℕ) where
  (m l s : ℕ)
  fit : m₀ < m ∧ l ≤ 2 ^ m ∧ s ≤ 2 ^ m

/-- An algorithm that is polynomial in this code runs in time `2 ^ O(m)`. -/
def Sizes.code {m₀ : ℕ} (t : Sizes m₀) : Tree := enc (t.m, t.l, t.s, 2 ^ t.m)

theorem Sizes.ptime {m₀ : ℕ} : PTime code fun t : Sizes m₀ => (t.m, t.l, t.s, 2 ^ t.m) := PTree.self

/-- **Theorem 10.5(b),** with `Setup` in place of the common random string. -/
theorem exists_setup {m₀ h : ℕ} {Secure : ℕ → ℕ → Prop} (obfuscators : Generic.Obfuscates (m₀ < ·) ([·]) h id id Secure) :
    ∃ setup : ∀ t : Sizes m₀, Law (CircuitObfuscator t.l t.s), PSample Sizes.code setup ∧ ∀ t β, Secure t.m β →
      ((setup t).pr fun O => ¬(O.Correct ∧ O.Hides (2 ^ β) (2 ^ t.l / 2 ^ β))) ≤ 1 / 2 ^ 2 ^ t.m := by
  obtain ⟨O, obf, eval, good⟩ := obfuscators
  -- Given the sizes and the string, both machines run in polynomial time, so their circuits can be written down.
  let e := ext (Sizes.code (m₀ := m₀)) fun t => Str (2 ^ (h * t.m))
  have sizes : PTime e fun p => (p.1.m, p.1.l, p.1.s, 2 ^ p.1.m) := Sizes.ptime.weaken
  have hl : PTime e fun p => p.1.l := sizes.snd.fst
  have hs : PTime e fun p => p.1.s := sizes.snd.snd.fst
  have time : PTime e fun p => 2 ^ p.1.m := sizes.snd.snd.snd
  have length := time.two_pow_mul h
  have args := sizes.fst.cons (hl.cons (hs.cons .nil))
  have string : PTime e fun p => p.2 := .var
  obtain ⟨C, hC, obfuscates⟩ := exists_netlist (e := e) (ι := fun p => Position p.1.l p.1.s ⊕ Fin (2 ^ (h * p.1.m)))
    (κ := fun p => Fin (2 ^ (h * p.1.m)))
    (fun p v => ((O (p.1.m, p.1.l, p.1.s)).fix p.2).obf (append (tables fun i => v (.inl i)).flatten fun i => v (.inr i)))
    (ptime_of_runs obf _ (·.1.1.fit) args.weaken time.weaken.pbound length.weaken
      (ptime_append string.weaken (ptime_append (ptime_flatten (by unfold tables; ptime)) (by ptime)))) (by ptime) (.fin length)
  obtain ⟨D, hD, evaluates⟩ := exists_netlist (e := e) (ι := fun p => Fin (2 ^ (h * p.1.m)) ⊕ Fin p.1.l) (κ := fun p => Fin p.1.s)
    (fun p v => ((O (p.1.m, p.1.l, p.1.s)).fix p.2).eval (append (fun i => v (.inl i)) fun i => v (.inr i)))
    (ptime_of_runs eval _ (·.1.1.fit) args.weaken time.weaken.pbound hs.weaken
      (ptime_append string.weaken (ptime_append (by ptime) (by ptime)))) (by ptime) (.fin hs)
  refine ⟨fun t => law fun w => ⟨_, _, C ⟨t, w⟩, D ⟨t, w⟩⟩,
    ⟨_, _, Sizes.ptime.snd.snd.snd.two_pow_mul h, CircuitObfuscator.ptime_mk length length hC hD, fun _ => rfl⟩,
    fun t β secure => ?_⟩
  -- A string that is good for the machines is good for the circuits.
  have rare := ((describes_bits _).prob_le_iff _ _).1 (good (t.m, t.l, t.s) t.fit)
  refine le_trans ((unif (Str _)).pr_mono fun w => mt fun ⟨keeps, hides⟩ => ?_) (rare.trans_eq (by simp [Generic.inv]))
  have circuits : Implements ((O (t.m, t.l, t.s)).fix w) (C ⟨t, w⟩) (D ⟨t, w⟩) :=
    ⟨fun _ _ => congrFun (obfuscates ⟨t, w⟩) _, fun _ _ => congrFun (evaluates ⟨t, w⟩) _⟩
  rw [show (2 ^ t.l / 2 ^ β : ℝ) = ((2 ^ t.l : ℕ) * Generic.inv β : ℚ) by simp [Generic.inv, div_eq_mul_inv]]
  exact ⟨circuits.correct keeps, circuits.hides (hides β secure)⟩

end NashFromLpn
