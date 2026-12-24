import Wallet.CompressingRingRoute
/-! Fnd.moves and Fnd.change name the roster's own policy and the opening of the change. Neither can be left open: on a compressing h,
some policy with the digest of any roster has fewer seats than t, and a note on one digest also opens on another. -/
open Classical
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.Par.Fnd
variable {W : Type} {P : Par W}
/-- What moves concludes, for a policy φ in place of the roster's own. -/
def MovesAt (F : Fnd P) (ρ : F.R) (φ : P.File) : Prop := ∀ (V : View P) (Hon : P.Yt → Prop), (∀ j, F.honest j → Hon (F.Y j F.name)) →
  φ ∈ V.files → ¬ V.Thf Hon → ∀ o ∈ V.named, o.kd = F.kd ρ → ∀ x ∈ V.ch, ∀ i, Shows x.f i o → F.Approved V x i o
variable {F : Fnd P}
example {ρ : F.R} (g : F.Good ρ) {pl} (s : Places ρ pl) (y0) : F.MovesAt ρ (file ρ pl y0) :=
  fun _ _ hon m nt _ ho e _ hx _ sh => moves g s hon m nt ho e hx sh
/-- Under a policy with fewer seats than t every spend is a theft, so the conclusion holds of any roster. -/
theorem short_policy (ρ : F.R) (φ : P.File) (k : φ.kd = F.kd ρ) (s : φ.N < φ.t) : F.MovesAt ρ φ := fun _ _ _ m nt o ho e x hx i sh =>
  (nt ⟨φ, m, o, ho, e.trans k.symm, x, hx, i, sh, fun S h => lt_of_le_of_lt ((Finset.card_le_card (t := Finset.range φ.N)
    fun p a => Finset.mem_range.mpr (h p a).1).trans_eq (Finset.card_range _)) s⟩).elim
end WitnessLedger.Par.Fnd
namespace WitnessLedger.MetInstances
open Par Toy Toy.Tm
/-- Three foreign lines: no honest member has a seat. -/
def bad : Fd.R := ⟨(), 2, [(z 5, ()), (z 6, ()), (z 7, ())]⟩
theorem bad_foreign : ∀ j, Fd.line j () ∉ bad.lines := by decide +kernel
def stub : Q.File := ⟨2, 1, fun _ => 0, fun _ => z 0, z 1796632554104622114, fun _ => some (z 8)⟩
/-- For some policy with its digest and its t, the conclusion holds of the attacker's roster. -/
theorem some_policy : stub.kd = Fd.kd bad ∧ stub.t = Fd.t ∧ Fd.MovesAt bad stub :=
  ⟨by decide +kernel, rfl, Fnd.short_policy bad stub (by decide +kernel) (by decide)⟩
/-- The policy that opens none of that roster's seats. -/
def badFile : Q.File := ⟨2, 3, fun _ => 0, fun _ => z 0, z 2, fun p => some (Fd.leaf bad p)⟩
def badNote : Q.Opening := ⟨Fd.kd bad, 3, 4, 5, 6, 10, 0⟩
/-- **Broken variant.** With that policy named, the attacker's roster fails: a spend with no entry is no theft. -/
theorem own_policy : badFile.kd = Fd.kd bad ∧ ¬ Fd.MovesAt bad badFile := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  let x : Q.Mined := ⟨0, ⟨⟨0, 2, 1, 0, [], [], [], []⟩, 0, 1, z 0, fun _ => badNote.nf 0, fun _ => 0, []⟩⟩
  have := h ⟨1, [(x, fun _ => ⟨fun _ => z 0, fun _ => z 0, z 0, z 0⟩)], [], [], [badNote], [badFile]⟩ (fun _ => True) (fun _ _ => trivial) (.head _)
    (by
      rintro ⟨φ, m, o, -, -, y, -, i, -, few⟩
      obtain rfl := List.mem_singleton.mp m
      exact absurd (few {0, 1} fun p hp => ⟨by revert p; decide, .inl fun c => nomatch c.1⟩) (by decide))
    badNote (.head _) rfl x (.head _) 0 ⟨two_pos, 0, by decide, .inl rfl⟩
  simp only [Fnd.Approved, List.not_mem_nil, false_and, exists_false, and_false, Finset.filter_false, Finset.card_empty, add_zero, ne_eq, not_not,
    Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton] at this
  omega
/-- A note on a foreign kd also opens on the good roster's kd. -/
theorem foreign_change : ∃ o o' : Q.Opening, o.kd = z 666 ∧ o'.kd = Fd.kd X0 ∧ o.cm = o'.cm ∧ o.kd ≠ o'.kd :=
  ⟨⟨z 666, 1, 1, 1, 1, 10, 0⟩, ⟨Fd.kd X0, 0, 0, 2, 1936852432451970188, 10, 0⟩, rfl, rfl, by decide +kernel, by decide +kernel⟩
end WitnessLedger.MetInstances
namespace WitnessLedger.Toy
open Par Tm
abbrev F3 : Fnd P := {
  M := Fin 3, Nm := Unit, Sh := Unit, X := Roster Tm Unit Unit, Wd := Unit, Y := fun m _ => 2 * m + 10, uw := fun _ _ => z 1, sh := fun _ _ => ()
  parse := some, hv := fun _ => z 2, wd := fun _ _ => (), test := fun _ => True, honest := (· ≠ 1), store := fun _ _ => True, name := (), t := 2 }
def ρ3 : F3.R := ⟨(), 2, [F3.line 0 (), (z 3, ()), F3.line 2 ()]⟩
/-- The toy's request, with the change on the policy's digest, and its bundle. -/
def r3 : P.Req := {r with ow := fun i => if i = 0 then P.h (.ow 9 (P.pk φ.kd 7 8)) else r.ow i}
def f3 : P.Form := r3.form (90 + ·) 6 1
noncomputable def V3 : View P := ⟨9, [(⟨8, f3⟩, r3.ports (90 + ·) 6)], V.ms, [(14, r3), (10, r3)], [o0], [Fnd.file ρ3 (·.val) 0]⟩
theorem only2 : ∀ i < 3, Shows f3 i o0 → i = 2 := by decide +kernel
/-- The premises of moves and change hold with a spend on chain: 2 of 3, one foreign line. -/
theorem named_met : F3.Good ρ3 ∧ Fnd.Places ρ3 (·.val) ∧ ¬ V3.Thf (fun y => y = 10 ∨ y = 14) ∧ ¬ V3.Dev ∧
    (∀ y ∈ V3.lg, y.2.Ok ∧ (∀ i o, y.2.ins i = some o → o.calls ⊆ o0.calls) ∧ y.2.ow 0 = P.h (.ow 9 (P.pk y.2.kd 7 8))) ∧
    o0 ∈ V3.named ∧ o0.kd = F3.kd ρ3 ∧ Shows f3 2 o0 ∧ (⟨8, f3⟩ : P.Mined) ∈ V3.ch := by
  have lg : ∀ y ∈ V3.lg, y.2 = r3 := by simp [V3]
  refine ⟨⟨rfl, rfl, rfl, trivial, (·.val), by decide +kernel, fun _ _ _ _ => Fin.ext⟩, ⟨by decide +kernel, fun _ _ _ _ => Fin.ext⟩, ?_, ?_,
    fun y h => lg y h ▸ ⟨{ok with}, fun _ _ e => (ins e).2 ▸ List.Subset.refl _, rfl⟩, .head _, by decide +kernel, by decide +kernel, .head _⟩
  · rintro ⟨φ', m, o, ho, -, x, hx, i, sh, few⟩
    obtain rfl := List.mem_singleton.mp m
    obtain rfl := List.mem_singleton.mp ho
    obtain rfl := List.mem_singleton.mp hx
    obtain rfl := only2 i sh.1 sh
    have y : ∀ j : Fin 3, j ≠ 1 → (Fnd.file (F := F3) ρ3 (·.val) 0).Y j = 2 * j + 10 := fun j h => by
      have e : ∃ k : Fin 3, k ≠ 1 ∧ k.val = j.val := ⟨j, h, rfl⟩
      exact (dif_pos e).trans (congrArg (2 * · + 10) e.choose_spec.2)
    refine absurd (few {0, 2} fun p hp => ?_) (by decide)
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by decide, .inr ⟨r3, (y 0 (by decide)).symm ▸ .tail _ (.head _), rfl, rfl⟩⟩
    · obtain rfl := Finset.mem_singleton.mp hp
      exact ⟨by decide, .inr ⟨r3, (y 2 (by decide)).symm ▸ .head _, rfl, rfl⟩⟩
  · rintro ⟨x, hx, y, hy, -, h⟩
    obtain rfl := List.mem_singleton.mp hx
    rw [lg y hy] at h
    rcases h with (h | h) | h | h | h | ⟨o, ho, i, hi, h⟩
    exacts [h rfl, h rfl, absurd h (by decide), absurd h (by decide), h rfl, by
      obtain rfl := List.mem_singleton.mp ho
      rcases h with ⟨c, h | ⟨β, ⟨t, lt, e, m⟩, h⟩⟩ | ⟨sh, c⟩
      · obtain ⟨_, a, -⟩ := Option.map_eq_some_iff.mp c
        obtain rfl := (ins a).1
        exact h ⟨rfl, fun _ => rfl⟩
      · exact h 2 (e ▸ (by have : t < 9 := lt; omega : t / 4 ≤ 2)) (by decide) (by
          show o0.nf 2 ∈ F (P := P) [⟨8, f3⟩] 2
          decide +kernel)
      · obtain rfl := only2 i hi sh
        exact c rfl]
end WitnessLedger.Toy
#print axioms WitnessLedger.MetInstances.some_policy
#print axioms WitnessLedger.MetInstances.own_policy
#print axioms WitnessLedger.MetInstances.foreign_change
#print axioms WitnessLedger.Toy.named_met
