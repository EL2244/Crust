import AnyHardCode.Advice.Descent.Loops
import AnyHardCode.Advice.Descent.Step

/-! # Descending to a solvable group

Each step at least halves the group, and in a solvable group the transporter finishes the search. If one eavesdropper breaks all
strings, a single circuit takes the steps for every setting. If each string has its own eavesdropper, we fix the setting, and wire
in the subgroups and the eavesdroppers that its descent meets. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv PermGroups

variable {I : Type} [Coded I] {S : I → Setting}

/-- The setting `i` and any one of its objects can be written with `w` bits. -/
def Short (S : I → Setting) (i : I) (w : ℕ) : Prop := ∀ y, codeLength (⟨i, y⟩ : Σ i, (S i).X) ≤ w

theorem Short.size_le {i : I} {w : ℕ} (short : Short S i w) : (enc i).size ≤ w := by
  have : (enc i).size + (enc (S i).x).size + 1 ≤ w := (codeLength_eq _).ge.trans (short (S i).x)
  omega

/-- Given the setting `i` and any copy of its object, `f` writes a mask that leads to this copy. -/
def SolvedBy {w : ℕ} (S : I → Setting) (i : I) (f : Str w → Str w) : Prop :=
  ∀ g ∈ (S i).G, ∃ h ∈ (S i).G, h • (S i).x = g • (S i).x ∧ f (codeBits w (⟨i, g • (S i).x⟩ : Σ i, (S i).X)) = codeBits w h

/-- A bound on the number of steps below `H`. -/
abbrev height {G : Type} [Group G] (H : Subgroup G) : ℕ := Nat.log 2 (Nat.card H)

theorem Setting.Efficient.pbound_height {α : Type} {e : α → Tree} {S : α → Setting} (hS : Efficient e S) :
    PBound e fun a => height (S a).G :=
  Scale.pbound hS.scale 1 fun a => (log_card_le _).trans ((S a).scale.points.trans_eq (Scale.bound_one _).symm)

theorem Setting.reaches_start (S : Setting) {g : Perm S.V} (mem : g ∈ S.G) : S.Reaches 1 S.G (g • S.x) :=
  ⟨one_mem _, le_rfl, g, mem, by simp⟩

/-- The last step, by the transporter. -/
theorem finds_last {α : Type} {e : α → Tree} {S : α → Setting} {O : α → Oracle} {g : ∀ a, Perm (S a).V}
    {H : ∀ a, Subgroup (Perm (S a).V)} {y : ∀ a, (S a).X} (hS : Setting.Efficient e S) (hg : PTime e g) (hH : PTime e H)
    (hy : PTime e y) (reaches : ∀ a, (S a).Reaches (g a) (H a) (y a)) (solvable : ∀ a, Group.IsSolvable (H a)) :
    Finds e O fun a h => h ∈ (S a).G ∧ h • (S a).x = y a := by
  refine PTime.finds (y := fun a => g a * (S a).transport (H a) (S a).x ((g a)⁻¹ • y a)) (by by_parts) fun a => ?_
  obtain ⟨mem, le, h, hh, copy⟩ := reaches a
  have found := (S a).transports _ le (solvable a) 1 (one_mem _) h hh
  rw [one_smul, copy] at found
  exact ⟨mul_mem mem (le found.1), by rw [mul_smul, found.2, smul_inv_smul]⟩

namespace Parties
variable (A : Parties S) (maroti : Maroti) (hS : Setting.Efficient enc S) {α : Type} {e : α → Tree} {i : α → I} {O : α → Oracle}
  {g : ∀ a, Perm (S (i a)).V} {H : ∀ a, Subgroup (Perm (S (i a)).V)} {y : ∀ a, (S (i a)).X} {σ ℓ w N : α → ℕ}
include maroti hS

/-! ## One eavesdropper for all strings -/

/-- Both halves of a step. -/
theorem finds_step (babai : HasStringIso e fun a => (S (i a)).scale.bound 13) (hi : PTime e i) (hσ : PTime e σ) (hℓ : PTime e ℓ)
    (hy : PTime e y) (hg : PTime e g) (hH : PTime e H) (long : ∀ a, Long S (i a) (σ a) (ℓ a))
    (breaks : ∀ a z, z.length = ℓ a → ¬SecureAgainst A.protocol (σ a) z (O a).eve)
    (reaches : ∀ a, (S (i a)).Reaches (g a) (H a) (y a)) (nonsolvable : ∀ a, ¬Group.IsSolvable (H a)) :
    Finds e O fun a (next : _ × _) => (S (i a)).Reaches next.1 next.2 (y a) ∧ next.2 < H a := by
  obtain ⟨_, first⟩ := A.finds_subgroup maroti babai hS hi hH hσ hℓ (reaches · |>.le) nonsolvable long (fun a _ => O a) breaks
  refine first.andThen fun _ a next found ha hnext => ?_
  exact (A.finds_coset (babai.pull a ha) hS (hi.pull a ha) (hH.pull a ha) hnext.snd (hg.pull a ha) (hy.pull a ha)
    (fun b => (found b).1.le) (fun b => (found b).2) fun b => reaches (a b)).andThen
    fun _ b _ moved hb hg => (hg.pair (hnext.fst.pull b hb)).finds fun c => ⟨moved c, (found (b c)).1⟩

/-- The whole descent. -/
theorem finds_mask (babai : HasStringIso e fun a => (S (i a)).scale.bound 13) (hi : PTime e i) (hσ : PTime e σ) (hℓ : PTime e ℓ)
    (hy : PTime e y) (long : ∀ a, Long S (i a) (σ a) (ℓ a))
    (breaks : ∀ a z, z.length = ℓ a → ¬SecureAgainst A.protocol (σ a) z (O a).eve)
    (copy : ∀ a, (S (i a)).Reaches 1 (S (i a)).G (y a)) : Finds e O fun a h => h ∈ (S (i a)).G ∧ h • (S (i a)).x = y a := by
  have setting := hS.pull i hi
  have solvable : Finds e O fun a (s : _ × _) => (S (i a)).Reaches s.1 s.2 (y a) ∧ Group.IsSolvable s.2 :=
    .until _ (fun _ s => height s.2) (fun a => (1, (S (i a)).G)) (by by_parts) (by by_parts) (by by_parts) setting.pbound_height
      copy fun _ a _ reaches nonsolvable ha hs =>
      (A.finds_step maroti hS (babai.pull a ha) (hi.pull a ha) (hσ.pull a ha) (hℓ.pull a ha) (hy.pull a ha) hs.fst hs.snd
        (fun _ => long _) (fun _ => breaks _) reaches nonsolvable).mono fun _ _ => .imp_right log_card_lt
  exact solvable.andThen fun _ a _ done ha hs =>
    finds_last (setting.pull a ha) hs.fst hs.snd (hy.pull a ha) (done · |>.1) (done · |>.2)

/-- **Part (a).** -/
theorem every_pair (babai : HasStringIso e N) (hσ : PTime e σ) (hℓ : PTime e ℓ) (hw : PBound e w)
    (room : ∀ a i, Short S i (w a) → (S i).scale.bound 13 ≤ N a ∧ Long S i (σ a) (ℓ a))
    (breaks : ∀ a z, z.length = ℓ a → ¬SecureAgainst A.protocol (σ a) z (O a).eve) :
    ∃ s, PBound e s ∧ ∀ a, ∃ C : _ → Str (w a) → Str (w a),
      HasOracleCirc C (s a) ∧ ∀ i, Short S i (w a) → SolvedBy S i (C (O a).guess) := by
  let Copy (a : α) := {p : Σ i, (S i).X // Short S p.1 (w a) ∧ (S p.1).Reaches 1 (S p.1).G p.2}
  have input : PTime (ext e Copy) (·.2.1) := PTree.self.snd
  replace room (p : Σ a, Copy a) := room p.1 _ p.2.2.1
  obtain ⟨s, polynomial, circuit⟩ := (A.finds_mask maroti hS ((babai.pull _ ptree_ext).mono (room · |>.1)) input.sigmaFst
    hσ.weaken hℓ.weaken input.sigmaSnd (room · |>.2) (breaks ·.1) (·.2.2.2)).exists_circuits
    (fun a (p : Copy a) => enc p.1) hw fun _ p => p.2.1 p.1.2
  refine ⟨s, polynomial, fun a => (circuit a (w a)).imp fun C => .imp_right fun runs i short g mem => ?_⟩
  exact (runs ⟨⟨i, _⟩, short, (S i).reaches_start mem⟩).imp fun _ => and_assoc.1

/-! ## One setting -/

variable (babai : HasStringIso e fun a => (S (i a)).scale.bound 13) (hi : PTime e i) (hσ : PTime e σ) (hℓ : PTime e ℓ)
  (long : ∀ a, Long S (i a) (σ a) (ℓ a)) (eve : α → Word → Oracle) (size : ∀ a z, HasCirc (eve a z).guess (σ a))
  (breaks : ∀ a z, z.length = ℓ a → ¬SecureAgainst A.protocol (σ a) z (eve a z).eve) (hw : PBound e w)
include babai hi hσ hℓ long size breaks hw

/-- Between the steps, the wires carry a coset `g H` and the copy `y`. -/
abbrev _root_.AnyHardCode.Advice.Setting.State (S : Setting) : Type := Perm S.V × Subgroup (Perm S.V) × S.X

/-- For a fixed subgroup, the outcome of the first half is wired in. -/
theorem exists_step_circuit (fits : ∀ a (s : (S (i a)).State), codeLength s ≤ w a) :
    ∃ s, PBound e s ∧ ∀ a, ∀ H ≤ (S (i a)).G, ¬Group.IsSolvable H → ∃ H' < H, ∃ f : Str (w a) → Str (w a), HasCirc f (s a) ∧
      ∀ g y, (S (i a)).Reaches g H y → ∃ g', (S (i a)).Reaches g' H' y ∧ f (codeBits _ (g, H, y)) = codeBits _ (g', H', y) := by
  let Stage (a : α) := {H // H ≤ (S (i a)).G ∧ ¬Group.IsSolvable H}
  obtain ⟨z, first⟩ := A.finds_subgroup (e := ext e Stage) (H := (·.2.1)) maroti (babai.pull _ ptree_ext) hS hi.weaken
    PTree.self.snd hσ.weaken hℓ.weaken (·.2.2.1) (·.2.2.2) (long ·.1) (eve ·.1) (breaks ·.1)
  obtain ⟨next, short, narrows⟩ := first.exists_short
  let Input (p : Σ a, Stage a) := {q : _ × _ // (S (i p.1)).Reaches q.1 p.2.1 q.2}
  let input (p) (q : Input p) := enc (q.1.1, p.2.1, q.1.2)
  let wired (p : Σ a, Stage a) : Tree := .node (ext e Stage p) (enc (next p))
  have all := PTree.self (e := fun q : Σ p, Input p => .node (wired q.1) (input q.1 q.2))
  have base : PTree wired (e ·.1) := PTree.self.fst.fst
  have second : Finds (fun q : Σ p, Input p => .node (wired q.1) (input q.1 q.2)) (fun q => eve q.1.1 (z q.1)) fun q s =>
      ∃ g, (S (i q.1.1)).Reaches g (next q.1).1 q.2.1.2 ∧ (g, (next q.1).1, q.2.1.2) = s :=
    (A.finds_coset (babai.pull (fun q : Σ p, Input p => q.1.1) all.fst.fst.fst) hS (hi.pull _ all.fst.fst.fst) all.snd.snd.fst
      all.fst.snd.snd all.snd.fst all.snd.snd.snd (fun q => (narrows q.1).1.le) (fun q => (narrows q.1).2) (·.2.2)).andThen
      fun _ q g moved hq hg => PTime.finds (y := fun b => (g b, (next (q b).1).1, (q b).2.1.2))
        (hg.node (hq.fst.snd.fst.node hq.snd.snd.snd)) fun b => ⟨_, moved b, rfl⟩
  obtain ⟨s, polynomial, circuit⟩ := second.exists_plain_circuits (O := fun p => eve p.1 (z p)) input (hw.pull _ base)
    (fun p _ => fits p.1 _) (hσ.pbound.pull _ base) fun p => size p.1 _
  have := hS.pull i hi
  obtain ⟨b, hb, le⟩ := (polynomial.pull_of_size (e' := ext e Stage) id ((PBound.size.add short).add (.const 1))).exists_forall_le
    (.subtype (by by_parts))
  refine ⟨b, hb, fun a H inside nonsolvable => ⟨_, (narrows ⟨a, H, inside, nonsolvable⟩).1, ?_⟩⟩
  obtain ⟨f, size, runs⟩ := circuit ⟨a, H, inside, nonsolvable⟩ (w a)
  refine ⟨f, size.mono (le _), fun g y reaches => ?_⟩
  obtain ⟨_, ⟨g', moved, rfl⟩, output⟩ := runs ⟨(g, y), reaches⟩
  exact ⟨g', moved, output⟩

/-- **Part (b).** -/
theorem one_point (short : ∀ a, Short S (i a) (w a)) :
    ∃ s, PBound e s ∧ ∀ a, ∃ f : Str (w a) → Str (w a), HasCirc f (s a) ∧ SolvedBy S (i a) f := by
  have setting := hS.pull i hi
  obtain ⟨W, hW, fits⟩ : Bounded e fun a => (S (i a)).State := by by_parts
  simp only [← codeLength_eq] at fits
  let input (a) (y) := enc (⟨i a, y⟩ : Σ i, (S i).X)
  let start (p : Σ a, (S (i a)).X) : (S (i p.1)).State := (1, (S (i p.1)).G, p.2)
  have time : PTime (fun p => .node (e p.1) (input p.1 p.2)) start :=
    PTime.pull (show PTime (ext e _) start by by_parts) id (PTree.self.fst.node PTree.self.snd.snd)
  obtain ⟨s₁, h₁, first⟩ := (time.finds (good := (start · = ·)) fun _ => rfl).exists_plain_circuits (O := (eve · []))
    input hw short hσ.pbound (size · [])
  obtain ⟨s₂, h₂, step⟩ := A.exists_step_circuit maroti hS babai hi hσ hℓ long eve size breaks hW fits
  let Last (a : α) := {s : (S (i a)).State // (S (i a)).Reaches s.1 s.2.1 s.2.2 ∧ Group.IsSolvable s.2.1}
  have state : PTime (ext e Last) (·.2.1) := PTree.self.snd
  have last := finds_last (O := fun p : Σ a, Last a => eve p.1 []) (setting.pull _ ptree_ext) state.fst
    state.snd.fst state.snd.snd (·.2.2.1) (·.2.2.2)
  obtain ⟨s₃, h₃, last⟩ := last.exists_plain_circuits (e := e) (O := (eve · [])) (fun a (s : Last a) => enc s.1) hW
    (fun a s => fits a s.1) hσ.pbound (size · [])
  refine ⟨_, (h₃.add (setting.pbound_height.mul h₂)).add h₁, fun a => ?_⟩
  have solves (H) (le : H ≤ (S (i a)).G) : ∃ f : Str (W a) → Str (w a), HasCirc f (s₃ a + height H * s₂ a) ∧
      ∀ g y, (S (i a)).Reaches g H y →
        ∃ h, (h ∈ (S (i a)).G ∧ h • (S (i a)).x = y) ∧ f (codeBits _ (g, H, y)) = codeBits _ h := by
    induction H using WellFoundedLT.induction with | _ H ih
    by_cases solvable : Group.IsSolvable H
    · obtain ⟨f, size, runs⟩ := last a (w a)
      exact ⟨f, size.mono (Nat.le_add_right ..), fun g y reaches => runs ⟨(g, H, y), reaches, solvable⟩⟩
    obtain ⟨H', lt, f, size, runs⟩ := step a H le solvable
    obtain ⟨rest, size', finishes⟩ := ih H' lt (lt.le.trans le)
    refine ⟨_, (size'.comp size).mono (by nlinarith [log_card_lt lt]), fun g y reaches => ?_⟩
    obtain ⟨g', moved, output⟩ := runs g y reaches
    simpa only [output] using finishes g' y moved
  obtain ⟨⟨f, size, starts⟩, rest, size', finishes⟩ := And.intro (first a (W a)) (solves _ le_rfl)
  refine ⟨_, size'.comp size, fun g mem => (finishes _ _ ((S (i a)).reaches_start mem)).imp fun h ⟨found, output⟩ => ?_⟩
  obtain ⟨_, rfl, started⟩ := starts (g • (S (i a)).x)
  exact ⟨found.1, found.2, (congrArg rest started).trans output⟩

end Parties

end AnyHardCode.Advice
