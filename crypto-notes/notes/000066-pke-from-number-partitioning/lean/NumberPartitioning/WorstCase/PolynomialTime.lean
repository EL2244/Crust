import NumberPartitioning.WorstCase.Algorithm
import Shared.Cryptography.Noise.Sampling

/-!
# The classical work takes polynomial time

Apart from the calls to the solver and to lattice reduction, the algorithm takes time polynomial in its sizes and in the
length of the list. Each definition gets one rule in the library's calculus, where `PTime e f` says that `f a` is computed in
polynomial time from the code `e a`, and `BTime` says the same of a number in binary.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Complexity Cryptography Finset

set_option synthInstance.maxSize 1000

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
  {q m N₀ n r L b K u ω : α → ℕ} [∀ a, NeZero (q a)]

/-! ## Signs, searches and combinations -/

@[local ptime] theorem ptime_sign {s : α → Bool} (hs : PTime e s) : PTime e fun a => sign (s a) :=
  .app (fun _ => sign) s (.const _) hs

@[local ptime] theorem ptime_isRight {s : ∀ a, ι a ⊕ κ a} (hs : PTime e s) : PTime e fun a => (s a).isRight :=
  PTime.sumCases (f := fun _ s => s.isRight) hs (.const false) (.const true)

@[local ptime] theorem btime_number {x : ∀ a, Str (m a)} (hx : PTime e x) : BTime e fun a => num (x a) :=
  Noise.btime_num (.of_listed_fin hx.listed) hx

@[local ptime] theorem listed_coeff (hK : PTime e K) : Listed e fun a => Coeff (K a) :=
  have value : BTime (ext e fun a => Fin (2 * K a + 1)) fun p => (p.2.val - K p.1 : ℤ) := by polytime
  Listed.of_surjective (f := fun a => (Coeff.equivFin (K a)).symm) (by ptime) value fun _ => Equiv.surjective _

variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {A : ∀ a, ι a → ZMod (q a)}

@[local ptime] theorem ptime_firstWith {p : ∀ a, ι a → Prop} (hι : Listed e ι) (hp : PDec (ext e ι) fun x => p x.1 x.2) :
    PTime e fun a => firstWith (p a) := by
  classical exact PTime.find? (.allOf hι) (.decide hp)

@[local ptime] theorem btime_combination {x : ∀ a, ι a → Coeff (K a)} (hq : BTime e q) (hx : PTime e x)
    (hA : BTime (ext e ι) fun p => A p.1 p.2) : BTime e fun a => combination (x a) (A a) := by
  have := hx.listed
  polytime

/-! ## Coordinates -/

/-- Lattice reduction can be carried out in polynomial time. -/
def Callable (e : α → Tree) (find : ∀ a, (Fin (r a) → ZMod (q a)) → Fin (r a) → Coeff (K a)) : Prop :=
  PTime (ext e fun a => Fin (r a) → Binary (ZMod (q a))) fun p => find p.1 fun i => (p.2 i).val

section
variable {find : ∀ a, (Fin (r a) → ZMod (q a)) → Fin (r a) → Coeff (K a)} {j : ∀ a, Fin (r a)}
  {y : ∀ a, Fin (r a) ⊕ Fin (n a) → ZMod (q a)}

theorem Callable.pull (h : Callable e find) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Callable e' fun a => find (φ a) :=
  PTime.pull h _ (hφ.ext_map _)

@[local ptime] theorem ptime_coordinates (hfind : Callable e find) (hr : PTime e r) (hn : PTime e n) (hj : PTime e j)
    (hy : BTime (ext e fun a => Fin (r a) ⊕ Fin (n a)) fun p => y p.1 p.2) :
    PTime e fun a => coordinates (find a) (j a) (y a) :=
  have input : PTime (ext e fun a => Fin (n a)) fun p i => Binary.mk (y p.1 (replace (j p.1) p.2 i)) := by polytime
  .lam (.fin hn) (PTime.substAlong (f := fun a (v : Fin (r a) → Binary (ZMod (q a))) => find a fun i => (v i).val) hfind
    Sigma.fst ptree_ext input)

@[local ptime] theorem ptime_usable {h : ∀ a, Coeff (K a)} (hfind : Callable e find) (hq : BTime e q) (hr : PTime e r)
    (hn : PTime e n) (hj : PTime e j) (hh : PTime e h)
    (hy : BTime (ext e fun a => Fin (r a) ⊕ Fin (n a)) fun p => y p.1 p.2) :
    PTime e fun a => usable (find a) (j a) (h a) (y a) :=
  have test {z : ∀ a, Fin (n a) → Fin (r a) → Coeff (K a)} (hz : PTime e z) : PTime e fun a =>
      ({o | combination (z a o) (fun i => y a (replace (j a) o i)) = 0 ∧ z a o (j a) = h a} : Finset (Fin (n a))) := by
        polytime
  test (ptime_coordinates hfind hr hn hj hy)

end

/-! ## Differencing -/

section
variable {T : ∀ a, Finset (Fin (n a))} {v : ∀ a, Fin (n a) → Fin (r a) → Coeff (K a)} {g : ∀ a, Grouping (n a)}
  {c c' : ∀ a, Fin (n a)}

@[local ptime] theorem ptime_terms (hT : PTime e T) (hg : PTime e g) (hc : PTime e c) :
    PTime e fun a => terms (T a) (g a) (c a) := by polytime

@[local ptime] theorem btime_total {i : ∀ a, Fin (r a)} (hT : PTime e T) (hv : PTime e v) (hg : PTime e g) (hc : PTime e c)
    (hi : PTime e i) : BTime e fun a => total (T a) (v a) (g a) (c a) (i a) := by polytime

@[local ptime] theorem pdec_match (hL : PTime e L) (hb : PTime e b) (hr : PTime e r) (hT : PTime e T) (hv : PTime e v)
    (hg : PTime e g) (hc : PTime e c) (hc' : PTime e c') :
    PDec e fun a => Match (L a) (b a) (T a) (v a) (g a) (c a) (c' a) := by
  simp only [match_iff]
  polytime

@[local ptime] theorem ptime_differencing (hL : PTime e L) (hb : PTime e b) (hr : PTime e r) (hn : PTime e n)
    (hT : PTime e T) (hv : PTime e v) : PTime e fun a => differencing (L a) (b a) (T a) (v a) :=
  have read {g : ∀ a, Grouping (n a)} (hg : PTime e g) : PTime e fun a => vanishingSigns (T a) (v a) (g a) := by polytime
  read (by polytime)

end

/-! ## A run -/

@[local ptime] theorem btime_questions {c : ∀ a, Coins (ι a) (κ a) (m a) (r a) (n a) (u a) (ω a)}
    {o : ∀ a, Fin (r a) ⊕ Fin (n a)} {i : ∀ a, κ a} (hq : BTime e q) (hu : PTime e u)
    (hA : BTime (ext e ι) fun p => A p.1 p.2) (hc : PTime e c) (ho : PTime e o) (hi : PTime e i) :
    BTime e fun a => questions (A a) (c a) (o a) (i a) := by polytime

@[local ptime] theorem btime_elements {c : ∀ a, Coins (ι a) (κ a) (m a) (r a) (n a) (u a) (ω a)}
    {x : ∀ a, Fin (r a) ⊕ Fin (n a) → κ a → Coeff 1} {o : ∀ a, Fin (r a) ⊕ Fin (n a)} (hq : BTime e q) (hu : PTime e u)
    (hA : BTime (ext e ι) fun p => A p.1 p.2) (hc : PTime e c) (hx : PTime e x) (ho : PTime e o) :
    BTime e fun a => elements (A a) (c a) (x a) (o a) := by polytime

@[local ptime] theorem ptime_keepRelation {B : ∀ a, Fin (r a) × κ a → ZMod (q a)} {x : ∀ a, Fin (r a) → κ a → Coeff 1}
    (hq : BTime e q) (hr : PTime e r) (hκ : Listed e κ) (hB : BTime (ext e fun a => Fin (r a) × κ a) fun p => B p.1 p.2)
    (hx : PTime e x) : PTime e fun a => keepRelation (B a) (x a) := by polytime

@[local ptime] theorem ptime_writeOut [∀ a, DecidableEq (ι a)] {I : ∀ a, Fin (n a) → κ a → Fin (u a) ⊕ Fin (u a) → ι a}
    {x : ∀ a, Fin (n a) → κ a → Coeff 1} {σ : ∀ a, Fin (n a) → Coeff 1} (hn : PTime e n) (hu : PTime e u) (hι : Listed e ι)
    (hκ : Listed e κ) (hI : PTime e I) (hx : PTime e x) (hσ : PTime e σ) : PTime e fun a => writeOut (I a) (x a) (σ a) := by
  polytime

@[local ptime] theorem ptime_firstRelation {x : ∀ a, κ a → ι a → Coeff 1} (hq : BTime e q) (hι : Listed e ι)
    (hκ : Listed e κ) (hA : BTime (ext e ι) fun p => A p.1 p.2) (hx : PTime e x) :
    PTime e fun a => firstRelation (A a) (x a) := by polytime

/-! ## The algorithm -/

/-- The modulus is known in binary, and the sizes in unary. -/
def Known (e : α → Tree) (q : α → ℕ) (Z : ∀ a, Sizes (m a) (N₀ a)) : Prop :=
  BTime e q ∧ PTime e m ∧ PTime e N₀ ∧ (PTime e fun a => (Z a).D) ∧ (PTime e fun a => (Z a).r) ∧ (PTime e fun a => (Z a).L) ∧
    (PTime e fun a => (Z a).b) ∧ PTime e fun a => (Z a).n

variable {Z : ∀ a, Sizes (m a) (N₀ a)}

omit [∀ a, NeZero (q a)] in
theorem Known.pull (known : Known e q Z) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Known e' (fun a => q (φ a)) fun a => Z (φ a) :=
  have ⟨hq, hm, hN₀, hD, hr, hL, hb, hn⟩ := known
  ⟨PTime.pull hq φ hφ, hm.pull φ hφ, hN₀.pull φ hφ, hD.pull φ hφ, hr.pull φ hφ, hL.pull φ hφ, hb.pull φ hφ, hn.pull φ hφ⟩

omit [∀ a, NeZero (q a)] in
theorem listed_runs (known : Known e q Z) : Listed e fun a => (Z a).Runs := by
  obtain ⟨-, _, -, _, _, -, -, _⟩ := known
  ptime

theorem ptime_ask (known : Known e q Z) : PTime (ext e fun a => (ι a → Binary (ZMod (q a))) × (Z a).AllCoins (ι a))
    fun p k i => Binary.mk ((Z p.1).ask (fun i => (p.2.1 i).val) p.2.2 k i) := by
  have := listed_runs known
  obtain ⟨_, _, _, _, _, _, _, _⟩ := known
  polytime

variable {find : ∀ a, (Z a).Finder (q a)} {j : ∀ a, Fin (Z a).r} {h : ∀ a, Coeff ((Z a).D ^ 3)}

theorem ptime_signs {y : ∀ a, Fin (Z a).r ⊕ Fin (Z a).n → ZMod (q a)} (known : Known e q Z) (hfind : Callable e find)
    (hj : PTime e j) (hh : PTime e h) (hy : BTime (ext e fun a => Fin (Z a).r ⊕ Fin (Z a).n) fun p => y p.1 p.2) :
    PTime e fun a => (Z a).signs (find a) (j a) (h a) (y a) :=
  have ⟨hq, _, _, _, hr, hL, hb, hn⟩ := known
  ptime_differencing hL hb hr hn (ptime_usable hfind hq hr hn hj hh hy) (ptime_coordinates hfind hr hn hj hy)

variable [∀ a, DecidableEq (ι a)]

/-- The result of one run, from its coins and the solver's answers. -/
theorem ptime_result {c : ∀ a, Coins (ι a) (Fin (Z a).r × Fin (N₀ a)) (m a) (Z a).r (Z a).n (u a) (ω a)}
    {x : ∀ a, Fin (Z a).r ⊕ Fin (Z a).n → Fin (Z a).r → Fin (N₀ a) → Coeff 1} (known : Known e q Z) (hι : Listed e ι)
    (hfind : Callable e find) (hu : PTime e u) (hj : PTime e j) (hh : PTime e h) (hA : BTime (ext e ι) fun p => A p.1 p.2)
    (hc : PTime e c) (hx : PTime e x) : PTime e fun a =>
      result (A a) ((Z a).signs (find a) (j a) (h a)) (c a) fun o => keepRelation (questions (A a) (c a) o) (x a o) := by
  have ⟨hq, _, hN₀, _, hr, _, _, hn⟩ := known
  have from_relations {z : ∀ a, Fin (Z a).r ⊕ Fin (Z a).n → Fin (Z a).r × Fin (N₀ a) → Coeff 1} (hz : PTime e z) :
      PTime e fun a => result (A a) ((Z a).signs (find a) (j a) (h a)) (c a) (z a) :=
    ptime_writeOut hn hu hι (by ptime) (by polytime) (by polytime) (ptime_signs known hfind hj hh (by polytime))
  exact from_relations (by polytime)

/-- The output of the algorithm. -/
theorem ptime_output {c : ∀ a, (Z a).AllCoins (ι a)} {x : ∀ a, (Z a).Calls → Fin (N₀ a) → Coeff 1} (known : Known e q Z)
    (hι : Listed e ι) (hfind : Callable e find) (hA : BTime (ext e ι) fun p => A p.1 p.2) (hc : PTime e c) (hx : PTime e x) :
    PTime e fun a => (Z a).finish (find a) (A a) (c a) (x a) := by
  have ⟨hq, _, hN₀, _, hr, _, _, hn⟩ := known
  have run : PTime (ext e fun a => (Z a).Runs) fun p => p.2 := .var
  have answers : PTime (ext e fun a => (Z a).Runs) fun p o t => x p.1 (p.2, o, t) := by polytime
  have each := ptime_result (A := fun p : Σ a, (Z a).Runs => A p.1) (c := fun p => c p.1 p.2)
    (known.pull Sigma.fst ptree_ext) (hι.pull Sigma.fst ptree_ext) (hfind.pull Sigma.fst ptree_ext) run.fst.fst.finVal
    run.fst.snd.snd.fst run.fst.snd.snd.snd (PTime.pull hA _ (ptree_ext.ext_map ι)) hc.unlam answers
  exact ptime_firstRelation hq hι (listed_runs known) hA (.lam (listed_runs known) each)

/-- The same, with the list, the coins and the answers as the input. -/
theorem ptime_finish (known : Known e q Z) (hι : Listed e ι) (hfind : Callable e find) :
    PTime (ext e fun a => ((ι a → Binary (ZMod (q a))) × (Z a).AllCoins (ι a)) × ((Z a).Calls → Fin (N₀ a) → Coeff 1))
      fun p => (Z p.1).finish (find p.1) (fun i => (p.2.1.1 i).val) p.2.1.2 p.2.2 := by
  have input := PTime.var (e := e)
    (ι := fun a => ((ι a → Binary (ZMod (q a))) × (Z a).AllCoins (ι a)) × ((Z a).Calls → Fin (N₀ a) → Coeff 1))
  have list := BTime.val input.fst.fst.unlam
  exact ptime_output (known.pull Sigma.fst ptree_ext) (hι.pull Sigma.fst ptree_ext) (hfind.pull Sigma.fst ptree_ext)
    list input.fst.snd input.snd

end NumberPartitioning.WorstCase
