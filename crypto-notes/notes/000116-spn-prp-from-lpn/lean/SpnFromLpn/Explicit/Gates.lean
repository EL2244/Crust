import Shared.Complexity.PolyTime.Calculus.List
import SpnFromLpn.Keyed.Circuit

/-!
# Keyed circuits as data

A gate is written as the triple of its wires. The operations that build circuits take polynomial time.
-/

noncomputable section
namespace SpnFromLpn
open Complexity

instance {W : Type} [Coded W] : Coded (KeyedGate W) :=
  .comap (fun g : KeyedGate W => (g.fst, g.snd, g.target)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

universe u
variable {α : Type u} {e : α → Tree} {V W : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (W a)] {g : ∀ a, KeyedGate (V a)}
  {c : ∀ a, KeyedCircuit (V a)} {f : ∀ a, V a → W a}

@[ptime] theorem KeyedGate.ptime_mk {x y z : ∀ a, V a} (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) :
    PTime e fun a => KeyedGate.mk (x a) (y a) (z a) := hx.pair (hy.pair hz)

theorem KeyedGate.ptime_wires (hg : PTime e g) : PTime e fun a => ((g a).fst, (g a).snd, (g a).target) := hg

@[ptime] theorem KeyedGate.ptime_fst (hg : PTime e g) : PTime e fun a => (g a).fst := (ptime_wires hg).fst
@[ptime] theorem KeyedGate.ptime_snd (hg : PTime e g) : PTime e fun a => (g a).snd := (ptime_wires hg).snd.fst
@[ptime] theorem KeyedGate.ptime_target (hg : PTime e g) : PTime e fun a => (g a).target := (ptime_wires hg).snd.snd

@[ptime] theorem KeyedGate.pdec_valid (hg : PTime e g) : PDec e fun a => (g a).Valid :=
  (PDec.ne (ptime_fst hg) (ptime_snd hg)).and <|
    (PDec.ne (ptime_fst hg) (ptime_target hg)).and (PDec.ne (ptime_snd hg) (ptime_target hg))

@[ptime] theorem KeyedGate.ptime_map (hg : PTime e g) (hf : PTime (Complexity.ext e V) fun p => f p.1 p.2) :
    PTime e fun a => (g a).map (f a) :=
  ptime_mk (hf.subst (f := f) (ptime_fst hg)) (hf.subst (f := f) (ptime_snd hg)) (hf.subst (f := f) (ptime_target hg))

@[ptime] theorem ptime_relabel (hc : PTime e c) (hf : PTime (ext e V) fun p => f p.1 p.2) :
    PTime e fun a => relabel (f a) (c a) :=
  hc.map (f := fun a => KeyedGate.map (f a)) <|
    KeyedGate.ptime_map (f := fun p : Σ a, KeyedGate (V a) => f p.1) .var (hf.pull _ (ptree_ext.ext_map V))

@[ptime] theorem ptime_repeated {n : α → ℕ} (hn : PTime e n) (hc : PTime e c) : PTime e fun a => repeated (n a) (c a) :=
  (hn.replicate hc).flatten

end SpnFromLpn
