import OTThreshold.Interaction.Loop
import OTThreshold.Threshold.Protocol

/-! # Amp runs in polynomial time, with logarithmically many messages

This is the part of Theorem 10.1 about cost. Each proof has one rule of `Makes` for each line in the description of a step.
The rules call the tactic `ptime` to check that the messages and the outputs take polynomial time. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity
open Cryptography (Str)

variable {α X Y : Type} [Coded X] [Coded Y] {e : α → Tree} {n : α → ℕ}

/-! ## From a source to a weak OT -/

section
variable {F : α → Source X Y → Source F2 F2}

theorem makes_addNoise (h : Makes e F) (N : LocalNoise) : Makes e fun a S => addNoise N (F a S) := by
  unfold addNoise
  apply (h.prod (.coins fun _ => Str N.coins)).map <;> ptime [ptime_table N.alice, ptime_table N.bob]

theorem makes_xorSamples (h : Makes e F) (hn : PTime e n) : Makes e fun a S => xorSamples (n a) (F a S) := by
  unfold xorSamples
  exact (h.iid fun a => Fin (n a)).map

theorem makes_crepeauKilian {F : α → Source X Y → Source Attempt Attempt} (h : Makes e F) :
    Makes e fun a S => crepeauKilian (F a S) := by
  unfold crepeauKilian
  refine Makes.map (Makes.bobSends (Makes.aliceSends ((h.iid fun _ => F2 × F2).prod (.coins fun _ => Sent)) ?_) ?_) ?_ ?_
  all_goals polytime [Option.map₂]

theorem makes_weakOT (h : Makes e F) (hn : PTime e n) (small : PBound e fun a => 2 ^ n a) :
    Makes e fun a S => weakOT (n a) (F a S) :=
  makes_crepeauKilian <|
    (h.map (f := fun _ => some) (g := fun _ => some)).levels parities (fun (x, a, b) => keep x a b) hn small

end

/-! ## From a weak OT to an OT -/

section
variable {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {G : (Σ a, ι a) → Source X Y → Source Sent Received}
  {F : α → Source X Y → Source Sent Received}

theorem makes_align (hι : Listed e ι) (h : Makes (ext e ι) G) : Makes e fun a S => align fun i => G ⟨a, i⟩ S := by
  unfold align
  exact .map (.bobSends (.prod (.pi hι h) (.coins fun _ => F2)))

theorem makes_majority (hι : Listed e ι) (h : Makes (ext e ι) G) : Makes e fun a S => majority fun i => G ⟨a, i⟩ S := by
  unfold majority vote
  exact .map (.aliceSends ((makes_align hι h).prod (.coins fun _ => Sent)))

theorem makes_reduceR (h : Makes e F) (hn : PTime e n) : Makes e fun a S => reduceR (n a) (F a S) := by
  unfold reduceR
  exact .map (makes_align (.fin hn) (h.pull Sigma.fst ptree_ext))

theorem makes_reduceS (h : Makes e F) (hn : PTime e n) : Makes e fun a S => reduceS (n a) (F a S) := by
  unfold reduceS
  exact .map (.aliceSends ((h.iid fun a => Fin (n a)).prod (.coins fun _ => Sent)))

end

/-- **Amp is efficient** if its numbers of samples are polynomial and its depth is logarithmic. It may follow any efficient
step `F`. -/
theorem makes_amp {F : ℕ → Source X Y → Source F2 F2} (hF : Makes enc F) (N : LocalNoise) {xors depth votes copies : ℕ → ℕ}
    (hx : PTime enc xors) (hd : PTime enc depth) (hv : PTime enc votes) (hc : PTime enc copies)
    (small : PBound enc fun κ => 2 ^ depth κ) :
    Makes enc fun κ S => amp N (xors κ) (depth κ) (votes κ) (copies κ) (F κ S) := by
  have tinyRatios := makes_xorSamples (makes_addNoise hF N) hx
  have weak := makes_weakOT (e := ext enc fun κ => Fin (depth κ + 1) × Fin (votes κ)) (n := fun p => p.2.1)
    (tinyRatios.pull Sigma.fst ptree_ext) (by ptime)
    ((small.pull Sigma.fst ptree_ext).two_pow_of_le fun p => Nat.le_of_lt_succ p.2.1.2)
  have voted := makes_majority (by ptime) weak
  exact makes_reduceS (makes_reduceR voted hc) hc

end OTThreshold.Amp
