import LpnObfuscation.General.RunningTime
import ThreeXors.Statements.GeneralTheorem
import ThreeXors.PostQuantum.FixingAnswers.Definitions
import Bridges.ThreeXors.Machines

/-! # Machines, padding and circuits

Running times are proved in the calculus of the shared library, where `PTime e f` says that `f a` is computed in polynomial time
from the code `e a`. This file leads into the calculus from the machines of Three XORs, and out of it to time bounds and to
circuits. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography
open ThreeXors.PostQuantum (HasSampler)

variable {α γ : Type} {e : γ → Tree}

/-! ## The algorithms of Three XORs -/

section Calls
variable {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n a b : ι → ℕ} {f : ∀ i, Str (a i) → Str (b i)}

/-- A call to an algorithm of Three XORs, on an index for which its running time is affordable. -/
theorem ptime_runs (h : Generic.Runs Ok args n (a := a) (b := b) f) (i : γ → ι) (ok : ∀ c, Ok (i c))
    (hargs : PTime e fun c => args (i c)) (time : PBound e fun c => 2 ^ n (i c)) (hb : PTime e fun c => b (i c))
    {x : ∀ c, Str (a (i c))} (hx : PTime e x) : PTime e fun c => f (i c) (x c) := by
  classical
  refine (Bridges.ptime_ofList (y := fun c => Bridges.toList (f (i c) (x c))) hb ?_).congr fun _ =>
    (Bridges.ofList_toList _).symm
  obtain ⟨M, k, runs⟩ := h
  have finite {X : Type} (h : ThreeXors.Finite X) : Finite X :=
    let ⟨l, hl⟩ := h
    Finite.of_surjective l.get fun a => List.get_of_mem (hl a)
  have := finite M.finite.1
  have := finite M.finite.2.1
  have := finite M.finite.2.2
  have readable : Function.Injective M.out := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h M.readable, absurd h.symm M.readable, rfl]
  have unary {l : γ → List ℕ} (hl : PTime e l) :
      PTime e fun c => (l c).flatMap fun k => List.replicate k true ++ [false] := by ptime
  refine Bridges.ptime_of_stackMachine (T := fun c => 2 ^ (k * n (i c))) M.prog M.main M.init M.inp readable
    ((unary hargs).append (Bridges.ptime_toList hx)) (time.two_pow_of_le_mul k fun _ => le_rfl) fun c => ?_
  have run := runs (i c) (ok c) (x c)
  rwa [Bridges.after_eq M, Bridges.str_eq (x c), Bridges.str_eq (f (i c) (x c))] at run

/-- The same call, on a string that is part of the input. -/
theorem ptime_runs_on (h : Generic.Runs Ok args n (a := a) (b := b) f) (i : γ → ι) (ok : ∀ c, Ok (i c))
    (hargs : PTime e fun c => args (i c)) (time : PBound e fun c => 2 ^ n (i c)) (hb : PTime e fun c => b (i c)) :
    PTime (ext e fun c => Str (a (i c))) fun p => f (i p.1) p.2 :=
  ptime_runs h (fun p : Σ c, Str (a (i c)) => i p.1) (ok ·.1) hargs.weaken (time.pull _ ptree_ext) hb.weaken .var

/-- The same call, after a test of the index. If the test fails, the output is zero. -/
theorem ptime_runs_if (h : Generic.Runs Ok args n (a := a) (b := b) f) (i : γ → ι) (ok : PDec e fun c => Ok (i c))
    (hargs : PTime e fun c => args (i c)) (time : PBound e fun c => 2 ^ n (i c)) (hb : PTime e fun c => b (i c))
    (g : ∀ c, Str (a (i c)) → Str (b (i c))) (passes : ∀ c, Ok (i c) → g c = f (i c))
    (fails : ∀ c, ¬Ok (i c) → g c = fun _ _ => 0) : PTime (ext e fun c => Str (a (i c))) fun p => g p.1 p.2 := by
  classical
  have zeros {k : γ → ℕ} (hk : PTime e k) : PTime e fun c (_ : Fin (k c)) => (0 : F2) := by ptime
  have tested : PTime (ext e fun c => Str (a (i c))) fun p => if Ok (i p.1) then f (i p.1) p.2 else 0 :=
    PTime.dite (f := fun (p : Σ c, Str (a (i c))) _ => f (i p.1) p.2) (g := fun _ _ => 0) ok.weaken
      (ptime_runs h _ (·.2) hargs.weaken.restrict ((time.pull _ ptree_ext).pull _ ptree_sub) hb.weaken.restrict
        PTime.var.restrict) (zeros hb).weaken.restrict
  refine tested.congr fun p => ?_
  split_ifs with test
  exacts [congrFun (passes p.1 test) p.2, congrFun (fails p.1 test) p.2]

end Calls

/-! ## Padding -/

section Padding
variable [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {T : α → ℕ}

/-- One can tell in polynomial time whether a counter has reached `T a`. -/
def Clocked (T : α → ℕ) : Prop := PDec (enc : α × ℕ → Tree) fun p => T p.1 ≤ p.2

/-- Run the machine for `T a` as long as the counter allows. -/
theorem clocked_of_constructible (h : PolyTimeIn T T) : Clocked T := by
  obtain ⟨M, c, computes⟩ := h
  have input : PTime (enc : α × ℕ → Tree) fun p => p.1 := PTime.self.fst
  have counter : PTime (enc : α × ℕ → Tree) fun p => p.2 := PTime.self.snd
  have steps := (input.codeLength.addNat counter).succ.powConst c
  have guess : PTime (ext (enc : α × ℕ → Tree) fun _ => ℕ) fun q => q.2 := .var
  have outputs := M.pdec_outputs (input.encode.weaken (ι := fun _ => ℕ)) guess.encode (steps.weaken (ι := fun _ => ℕ))
  have test := PDec.bexLT
    (p := fun (p : α × ℕ) (k : ℕ) => M.Outputs (encode p.1) (encode k) ((codeLength p.1 + p.2 + 1) ^ c)) counter.succ outputs
  refine PDec.congr test fun p => ⟨fun le => ⟨T p.1, Nat.lt_succ_of_le le, ?_⟩, ?_⟩
  · exact (computes p.1).mono (Nat.pow_le_pow_left (by omega) c)
  · rintro ⟨k, lt, outputs⟩
    have eq : T p.1 = k := encode_injective ((computes p.1).unique outputs)
    omega

theorem Clocked.weaken (h : Clocked T) : Clocked fun p : Σ a, X a => T p.1 :=
  PDec.pull h (fun p : (Σ a, X a) × ℕ => (p.1.1, p.2)) (PTree.self.fst.fst.node PTree.self.snd)

theorem Clocked.efficientIn (h : Clocked T) {f : ∀ a, X a → Y a} (hf : PTime (ext (paddedBy T) X) fun p => f p.1 p.2) :
    EfficientIn T f :=
  (polyTimeIn_iff_ptime (T := fun p : Σ a, X a => T p.1) h.weaken).2
    (hf.pull id ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))

theorem Clocked.randomizedIn (h : Clocked T) {f : ∀ a, X a → Law (Y a)}
    (hf : PSample (ext (paddedBy T) X) fun p => f p.1 p.2) (short : Bounded (paddedBy T) X) : RandomizedIn T f := by
  obtain ⟨coins, g, few, fast, eq⟩ := hf.common (Z := fun a _ => Y a) short
  have input : PTime (ext (paddedBy T) fun a => X a × Str (coins a)) fun p => p.2 := .var
  exact ⟨coins, fun a p => g a p.1 p.2, (polyTimeIn_iff_ptime h).2 few, h.efficientIn <|
    fast.pull (fun p : Σ a, X a × Str (coins a) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ((ptree_ext.node input.fst).node input.snd), eq⟩

end Padding

/-! ## Circuits -/

theorem sampler_mono {k s s' : ℕ} {μ : Law (Str k)} (h : HasSampler μ s) (le : s ≤ s') : HasSampler μ s' :=
  let ⟨short, r, few, X, small, eq⟩ := h
  ⟨short.trans le, r, few.trans le, X, small.mono le, eq⟩

/-- A randomized algorithm with its input wired in is a circuit of polynomial size. -/
theorem sampler_of_psample {X : γ → Type} [∀ c, Coded (X c)] {k : γ → ℕ} {f : ∀ c, X c → Law (Str (k c))}
    (h : PSample (ext e X) fun p => f p.1 p.2) (short : Bounded e X) : ∃ s, PBound e s ∧ ∀ c x, HasSampler (f c x) (s c) := by
  have outputs := h.length
  obtain ⟨r, g, coins, fast, eq⟩ := h
  obtain ⟨s, gates, circuit⟩ := fast.hasCirc (.cube coins) (.cube outputs)
  obtain ⟨b, hb, le⟩ := ((outputs.pbound.add coins.pbound).add gates).exists_forall_le short
  refine ⟨b, hb, fun c x => ?_⟩
  have : k c + r ⟨c, x⟩ + s ⟨c, x⟩ ≤ b c := le ⟨c, x⟩
  exact ⟨by simp only [len_fun, len_F2, Fintype.card_fin]; omega, r ⟨c, x⟩, by omega, g ⟨c, x⟩,
    (circuit ⟨c, x⟩).mono (by omega), eq ⟨c, x⟩⟩

end LpnObfuscation
