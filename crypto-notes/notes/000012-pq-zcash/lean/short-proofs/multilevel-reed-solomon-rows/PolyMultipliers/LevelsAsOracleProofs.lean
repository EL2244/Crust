import PolyMultipliers.OracleProofDefinitions
import PolyMultipliers.SeveralTrees
import PolyMultipliers.NamedLevels
/-! Levels and towers written as oracle proofs. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels

variable {Pos Col Out Out' B K F L V W M Ch Uu Ξ Y Y' Q St O Wit : Type} [Inhabited Col] [Field B]
  [Field K] [Field F] [Field L] [Algebra B K] [Algebra B L] [AddCommGroup V] [Module F V] [Fintype F]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Uu] [Fintype Ξ] [Fintype Q] {Dom : Finset B} {s N : ℕ}

theorem iop_bind (ι : Iop Pos Col Out) (f : Out → Iop Pos Col Out') (Us : List (Pos → Col)) :
    (ι.bind f).toProto Us = (ι.toProto Us).bind fun o => (f o.1).toProto o.2 := by
  induction ι generalizing Us <;> simp only [Iop.bind, Iop.toProto, Proto.bind, *]

theorem iop_lift (π : Proto Out) (Us : List (Pos → Col)) : (Iop.lift π).Runs Us π := by
  unfold Iop.Runs
  induction π <;> simp only [Iop.lift, Iop.toProto, Proto.bind, *]

theorem iop_runs_bind {ι : Iop Pos Col Out} {f : Out → Iop Pos Col Out'} {Us : List (Pos → Col)}
    {π : Proto Out} {g : Out → Proto Out'} (h : ι.Runs Us π) (h' : ∀ o, (f o).Runs Us (g o)) :
    (ι.bind f).Runs Us (π.bind g) := by
  unfold Iop.Runs at *
  rw [iop_bind, h, Proto.bind_assoc, Proto.bind_assoc]
  exact congrArg _ (_root_.funext h')

lemma iop_readAll (j : ℕ) (xs : List Pos) (Us : List (Pos → Col)) : ∃ cols,
    (Iop.readAll j xs).toProto Us = .done (cols, Us) ∧ ∀ x ∈ xs, cols x = Us[j]?.getD default x := by
  induction xs with
  | nil => exact ⟨default, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨cols, e, h⟩ := ih
    refine ⟨Function.update cols x (Us[j]?.getD default x), ?_, fun y hy => ?_⟩
    · rw [Iop.readAll, Iop.toProto, iop_bind, e]; rfl
    · by_cases e : y = x
      · rw [e, Function.update_self]
      · rw [Function.update_of_ne e, h y ((List.mem_cons.1 hy).resolve_left e)]

theorem iop_compose {ι : Iop Pos Col Out} {f : Out → Iop Pos Col Out'} {Us : List (Pos → Col)}
    {good : Out' × List (Pos → Col) → Prop}
    (h : (ι.toProto Us).RBR fun o => ((f o.1).toProto o.2).RBR good) :
    ((ι.bind f).toProto Us).RBR good := by
  rw [iop_bind]
  exact (Proto.rbr_bind _ _).2 h

theorem iop_down {l n j : ℕ} {pts : Q → List Pos} (εq : ℝ≥0)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V) {v : Q → (Pos → Col) → (Fin l → Bool) → F}
    (hv : ∀ q U U', (∀ x ∈ pts q, U x = U' x) → v q U = v q U') {Us : List (Pos → Col)}
    {U : Pos → Col} (hU : Us[j]? = some U) :
    (Iop.down j pts εq w v).Runs Us (handDown εq w fun q => v q U) := by
  unfold Iop.Runs Iop.down handDown
  simp only [Iop.toProto, Proto.bind]
  congr 1
  funext c
  obtain ⟨cols, e, h⟩ := iop_readAll j (pts c.1) Us
  rw [iop_bind, e, ← hv c.1 cols U (by simpa [hU] using h)]
  exact iop_lift _ Us

theorem iop_named {Off : Set (Fin s → M → Dom → K)} {ε₁ ε₂ : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {good : Stage St K W M O Dom s N → Prop} (h : (level Off ε₁ z name ε₂ name' π).RBR good)
    (pos : Dom → Pos) (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) {ι : St → Iop Pos Col O}
    {Us : List (Pos → Col)} (hι : ∀ U st, (ι st).Runs (Us ++ [U]) (π st)) :
    ((Iop.named Ch Uu Y Ξ Y' ε₁ ε₂ ι).toProto Us).RBR fun o =>
      ∃ U, o.2 = Us ++ [U] ∧ good (Iop.state z name name' off row (U ∘ pos) o.1) := by
  intro U
  obtain ⟨bad, b1, b2⟩ := h (⟨_, hOff (U ∘ pos)⟩, fun i m x => row (U (pos x)) i m)
  refine ⟨bad, b1, fun c hc y => ?_⟩
  obtain ⟨bad', c1, c2⟩ := b2 c hc y
  refine ⟨bad', c1, fun ξ hξ y' st => ?_⟩
  have := (Proto.rbr_bind (π st) _).1 (c2 ξ hξ y' st)
  refine iop_compose ?_
  rw [hι U st]
  refine (Proto.rbr_bind _ _).2 (this.mono fun o ho => ?_)
  exact ⟨U, rfl, ho⟩

theorem iop_last {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {π : Ch → St → Proto (Final (W × M) L)} {pts : Q → List Dom}
    {ext : (W → M → Dom → B) → Finset Dom → Option Wit} {Rel : St → Wit → Prop}
    (h : (compile Off ε₁ z N π εq (fun q => {x | x ∈ pts q}) ext).Knowledge Rel)
    (pos : Dom → Pos) (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off)
    {ι : Ch → St → Iop Pos Col (Final (W × M) L)} {Us : List (Pos → Col)}
    (hι : ∀ U χ st, (ι χ st).Runs (Us ++ [U]) (π χ st)) :
    ((Iop.last Us.length pos off row ε₁ z N ι εq pts).toProto Us).RBR fun o =>
      ∃ U, o.2 = Us ++ [U] ∧ (o.1.2 → ∃ w ∈ ext (o.1.1.state z off row (U ∘ pos)).U
        (o.1.1.state z off row (U ∘ pos)).S, Rel o.1.1.st w) := by
  intro U
  obtain ⟨bad, b1, b2⟩ := h (⟨_, hOff (U ∘ pos)⟩, fun i c x => row (U (pos x)) i c)
  refine ⟨bad, b1, fun χ hχ g st => ?_⟩
  have := (Proto.rbr_bind (π χ st) _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st))
  refine iop_compose ?_
  rw [hι U χ st]
  refine (Proto.rbr_bind _ _).2 (this.mono fun o ho => ?_)
  obtain ⟨bad', c1, c2⟩ := ho
  refine ⟨bad', c1, fun q hq => ?_⟩
  obtain ⟨cols, e, hc⟩ := iop_readAll Us.length ((pts q).map pos) (Us ++ [U])
  refine iop_compose ?_
  rw [e]
  refine ⟨U, rfl, fun ha => c2 q hq ⟨ha.1, fun x hx => ?_⟩⟩
  have e' : cols (pos x) = U (pos x) := by simpa using hc _ (List.mem_map_of_mem hx)
  simpa only [Transcript.state, agree, mem_filter, Function.comp, e'] using ha.2 x hx

theorem iop_tower {Wit' : Type} {Off : Set (Fin s → M → Dom → K)} {ε₁ ε₂ : ℝ≥0}
    {z : Ch → Fin s → W → K[X]} {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'}
    {π : St → Proto O} {valid : Stage St K W M O Dom s N → Wit' → Prop}
    {ext : Stage St K W M O Dom s N → Wit' → Option Wit} {Rel : St → Wit → Prop}
    (h : (level Off ε₁ z name ε₂ name' π).RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel p.st w)
    (pos : Dom → Pos) (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) {ι : St → Iop Pos Col O}
    {Us : List (Pos → Col)} (hι : ∀ U st, (ι st).Runs (Us ++ [U]) (π st))
    {next : (Ch × Uu) × Y × Ξ × Y' × St × O → Iop Pos Col (Out × Prop)}
    {ext' : Out → List (Pos → Col) → Option Wit'}
    (h' : ∀ U tr, ((next tr).toProto (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧ (o.1.2 →
      ∃ f ∈ ext' o.1.1 o.2, valid (Iop.state z name name' off row (U ∘ pos) tr) f)) :
    (((Iop.named Ch Uu Y Ξ Y' ε₁ ε₂ ι).bind fun tr => (next tr).bind fun o =>
      .done ((tr, o.1), o.2)).toProto Us).RBR fun o => Us <+: o.2 ∧ (o.1.2 →
        let p := Iop.state z name name' off row (o.2[Us.length]?.getD default ∘ pos) o.1.1.1
        ∃ w ∈ (ext' o.1.1.2 o.2).bind (ext p), Rel p.st w) := by
  refine iop_compose ((iop_named h pos off row hOff hι).mono ?_)
  rintro ⟨tr, _⟩ ⟨U, rfl, hp⟩
  refine iop_compose ((h' U tr).mono ?_)
  rintro ⟨o, _⟩ ⟨⟨Vs, rfl⟩, ho⟩
  refine ⟨⟨[U] ++ Vs, (List.append_assoc _ _ _).symm⟩, fun ha => ?_⟩
  obtain ⟨f, e, hf⟩ := ho ha
  obtain ⟨w, e', hw⟩ := hp f hf
  have eU : (Us ++ [U] ++ Vs)[Us.length]?.getD default = U := by simp
  dsimp only
  rw [eU]
  exact ⟨w, Option.mem_bind_iff.2 ⟨f, e, e'⟩, hw⟩
end PolyMultLevels
