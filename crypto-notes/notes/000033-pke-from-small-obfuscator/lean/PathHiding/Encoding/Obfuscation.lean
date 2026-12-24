import PathHiding.Encoding.Correctness

/-!
# How the proof uses the obfuscator

Two descriptions of one function have indistinguishable obfuscations. So the hybrids speak of *the* obfuscation of a
function, and a reduction can produce it from any small circuit for that function. This is the only place where the
security of the obfuscator is used. From here on, to change a program without changing its truth table is to change
nothing.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

/-- **Lemma 7.4(b).** Wiring `x` into a circuit gives a description whose bits are bits of `x` and constants. -/
theorem exists_description {X Y : Type} [Bits X] [Coded (Idx X)] [Bits Y] [Coded (Idx Y)] {l t : ℕ} (s : ℕ)
    (F : X → Str l → Y) (pos : 0 < l) (h : HasCirc (fun p : X × Str l => F p.1 p.2) t) :
    ∃ code : X → Description l s, IsProj code ∧
      (len X + t ≤ s → ∀ x, (code x).run = fun z => Padding.write s (bits (F x z))) := by
  obtain ⟨gates, run⟩ := hasCirc_iff_gates.1 h
  let C : Netlist (Idx X ⊕ Fin l) (Idx Y) := ⟨t, gates.rename (Sum.map id Sigma.fst) id⟩
  refine ⟨fun x => .ofCircuit s C (bits x), .pi fun p => ?_, fun fits x => funext fun z => ?_⟩
  · show IsProj fun x => (describe s C p).elim (bits x) id
    cases describe s C p
    exacts [IsProj.id.bit _, .const _]
  · have same : C.run (Sum.elim (bits x) z) = gates.run (bits (x, z)) :=
      (gates.run_rename _ _ _).trans (congrArg gates.run (funext (by rintro (i | i) <;> rfl)))
    exact (Description.run_ofCircuit (C := C) pos fits _ z).trans (congrArg (Padding.write s) (same.trans (run (x, z))))

/-- The hypotheses of Theorem 11.1(b), and the path that is to be hidden. -/
structure Setting extends Encoder where
  (S : ℕ) (ε : ℝ) (margin : ℕ)
  room : toEncoder.HasRoom
  large : (toPlan.size + 2) ^ margin ≤ s
  generator : Pseudorandom (law G.run) S ε
  obfuscator : O.Hides S ε
  /-- The bit that the path reads at each depth. -/
  turn : ℕ → F2
  /-- The state that branches off there. -/
  siblingState : ℕ → Str P.stateLength

namespace Setting
variable (A : Setting) {j k : ℕ}

/-- Losses may be polynomial in the length of the truth table. -/
def budget : Budget :=
  ⟨A.size + 2 ^ (A.layerBits + A.gateBits) + 2 ^ A.gateBits + A.O.work, A.S, A.ε, A.generator.nonneg, A.margin⟩

theorem secureGenerator : SecureGenerator A.budget A.G :=
  have le : A.size ≤ A.budget.size := Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  ⟨le_trans (by unfold Plan.size; omega) le, le_trans (by unfold Plan.size; omega) le, A.generator⟩

/-- The obfuscation of some description of `f`. -/
def obfuscation (f : A.Address → A.Entry) : Law (Str A.O.length) :=
  law (A.O.obf (Classical.epsilon fun c : Description A.l A.s => c.run = A.asTable f))

theorem obf_alike {f : A.Address → A.Entry} {c : Description A.l A.s} (h : c.run = A.asTable f) :
    law (A.O.obf c) ∼[A.budget, 0] A.obfuscation f :=
  .of_indist (A.obfuscator _ _ (h.trans (Classical.epsilon_spec (p := fun c : Description A.l A.s => c.run = _) ⟨c, h⟩).symm))

/-- A reduction can obfuscate a small program into which its challenge `x` is wired. -/
theorem feasible_obfuscation {X : Type} [Bits X] [Coded (Idx X)] (F : X → A.Address → A.Entry)
    (program : Small A.size j fun p : X × A.Address => F p.1 p.2) (short : AtMost A.size k (len X)) :
    Feasible A.budget (k + j + 1 + 1 + 1) fun x => A.obfuscation (F x) := by
  obtain ⟨code, wired, run⟩ := exists_description A.s (fun x z => F x (resize _ _ z)) A.room.inputs_pos
    (program.hasCirc.comp_proj (IsProj.id.fst.prodMk (isProj_resize.comp IsProj.id.snd)) :)
  have runs : Feasible A.budget 1 fun x => law (A.O.obf (code x)) :=
    .of_small (unif _) (F := fun x => A.O.obf (code x)) fun ρ =>
      .of_hasCirc (A.O.obfCircuit.hasCirc_run.comp_proj (wired.sumElim (.const ρ)))
        (.of_le_base (le_trans (by have := A.O.le_work; omega) (Nat.le_add_left A.O.work _)))
  refine runs.of_alike (j := k + j + 1) fun x => ⟨fun margin => ?_⟩
  have fits := ((short.add (k := j) ⟨le_rfl⟩).mono margin).le.trans A.large
  exact ((A.obf_alike (f := F x) (run fits x)).symm.mono (Nat.zero_le _)).indist margin

end Setting

/-- What is computed from one value of a pseudorandom function may be exchanged as if that value were uniform, even in the
presence of the punctured key. -/
theorem exchange_at_puncture {i₁ i₂ i₃ i₄ i₅ : ℕ} : ∃ e, ∀ {A : Budget} {N w : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ {Y Z : Type} [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y] [Bits Z] (z : Str w)
      (f f' : Y → Z), law f ∼[A, i₁] law f' → Small A.size i₂ f → Small A.size i₃ f' → AtMost A.size i₄ (len Y) →
      AtMost A.size i₅ w → (law fun key => ((keyTree G Y).coPath key z, f (prf G Y key z))) ∼[A, e]
        law fun key => ((keyTree G Y).coPath key z, f' (prf G Y key z)) :=
  ⟨_, fun {A N w G} hG Y Z _ _ _ _ _ _ z f f' alike _ _ short depth =>
    have punctured := prf_punctured_alike.choose_spec hG Y short depth z
    calc _ ∼[A, _] law fun p : (Fin w → Str N) × Y => (p.1, f p.2) := punctured.map (fun p => (p.1, f p.2)) (by small)
      _ ∼[A, _] law fun p : (Fin w → Str N) × Y => (p.1, f' p.2) :=
        (alike.prod_right (unif (Fin w → Str N))).congr (law_prod _) (law_prod _)
      _ ∼[A, _] _ := (punctured.map (fun p => (p.1, f' p.2)) (by small)).symm⟩

end PathHiding
