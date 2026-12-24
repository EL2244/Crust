import AnyHardCode.Advice.Descent.FalseLabel
import AnyHardCode.Advice.Descent.Narrowing
import AnyHardCode.Advice.Descent.Strings

/-! # One step of the descent

A step has two halves. The first looks only at `x`. It finds a proper subgroup, with Eve's help if a label is false. The second
moves the given copy into the orbit of `x` under that subgroup. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv PermGroups
open scoped Pointwise

variable {I : Type} [Coded I] {S : I → Setting}

/-! ## Protocol strings -/

/-- What a protocol string is made from: a setting, a false label, the level `σ` of security, and the length `ℓ`. -/
abbrev Script (S : I → Setting) : Type := Σ i, FalseLabel (S i) × ℕ × ℕ

namespace Script
variable (z : Script S)

abbrev setting : Setting := S z.1
abbrev label : FalseLabel z.setting := z.2.1
abbrev σ : ℕ := z.2.2.1
abbrev ℓ : ℕ := z.2.2.2

/-- The parties aim at the error `1 / 2σ`. -/
abbrev input : Input S := ⟨z.1, z.label, Nat.log 2 z.σ + 2⟩

/-- Their input, padded to the length `ℓ`. -/
def string : Word := encode z.input ++ .replicate (z.ℓ - (encode z.input).length) false

/-- There are two tests for each coset of the first line. -/
abbrev Test : Type := {j : Set (Perm z.setting.V) × F2 // j ∈ premises z.setting.scale z.label.H z.label.M ×ˢ Finset.univ}

end Script

/-- Strings of length `ℓ` have room for every false label of the setting `i`. -/
def Long (S : I → Setting) (i : I) (σ ℓ : ℕ) : Prop := 0 < σ ∧ ∀ w, codeLength (Script.input (S := S) ⟨i, w, σ, ℓ⟩) ≤ ℓ

/-- The parties, with their tests. If Eve breaks a string, then her success on one of its tests, suitably magnified, takes distant
values at two copies of `x`: distant enough to leave a gap, since there are at most `bound 13` cosets. -/
structure Parties (S : I → Setting) where
  protocol : Word → BitAgreement
  uniform : IsUniform protocol
  test : ∀ z : Script S, Set (Perm z.setting.V) × F2 → z.setting.X → Law (List Word × F2)
  draws : PApprox (ext enc fun z : Script S => (Set (Perm z.setting.V) × F2) × z.setting.X) fun p => test p.1 p.2.1 p.2.2
  blind : ∀ z j y, ∀ k ∈ groupOf j.1, test z j (k • y) = test z j y
  magnify : Script S → ℕ
  time : PTime enc magnify
  spread : ∀ (z : Script S) (eve : Eve), 0 < z.σ → ¬SecureAgainst protocol z.σ z.string eve →
    ∃ E ∈ premises z.setting.scale z.label.H z.label.M, ∃ v, ∃ g ∈ z.label.H, ∃ h ∈ z.label.H,
      12 * z.setting.scale.bound 13 + 6 <
        magnify z * eve.success (test z (E, v) (g • z.setting.x)) - magnify z * eve.success (test z (E, v) (h • z.setting.x))

theorem nonempty_parties (maroti : Maroti) (hS : Setting.Efficient enc S) : Nonempty (Parties S) := by
  obtain ⟨P, test, loss, uniform, error, hloss, draws, blind, spread⟩ := exists_protocol maroti hS
  obtain ⟨P', uniform', same⟩ := uniform.exists_on_strings
  have input : PTime enc (Script.input (S := S)) := by polytime
  have := hloss.pull _ input
  have := Scale.ptime_bound (hS.scale.pull _ (show PTime enc fun z : Script S => z.1 by polytime)) 13
  refine ⟨P', uniform', fun z j y => (test z.input (j.1, j.2, y)).map fun o => (z.string :: o.1, o.2),
    .map (draws.pull (fun p : Σ z : Script S, (Set (Perm z.setting.V) × F2) × z.setting.X => ⟨p.1.input, p.2.1.1, p.2.1.2, p.2.2⟩)
      (input.weaken.node (PTime.var.fst.fst.pair (PTime.var.fst.snd.pair PTime.var.snd)))) (by polytime),
    fun z j y k mem => by rw [blind z.input j.1 j.2 y k mem],
    fun z => (12 * z.setting.scale.bound 13 + 7) * (2 * z.σ * (loss z.input + 1)), by by_parts, fun z eve pos breaks => ?_⟩
  set σ := z.σ
  -- The error is small, so Eve's advantage is large.
  have small : (1 : ℝ) / 2 ^ (Nat.log 2 σ + 2) ≤ 1 / (2 * σ) := by
    rw [pow_succ']
    gcongr
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two σ).le
  have halves : (1 : ℝ) / (2 * σ) + loss z.input * (1 / (2 * σ * (loss z.input + 1))) ≤ 1 / σ := by field_simp; linarith
  have advantage : 1 / σ < Eve.advantage (fun t => eve (z.string :: t)) (P z.input) := by
    refine lt_of_not_ge fun low => breaks ⟨(same ..).1.trans_le ?_, ((same ..).2 _).trans_le low⟩
    exact ((error _).trans small).trans ((le_add_of_nonneg_right (by positivity)).trans halves)
  obtain ⟨E, mem, v, g, hg, h, hh, gap⟩ := spread z.input _ (1 / (2 * σ * (loss z.input + 1))) (by positivity)
    (lt_of_le_of_lt (by linarith) advantage)
  refine ⟨E, mem, v, g, hg, h, hh, mul_sub (α := ℝ) .. ▸ lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _))⟩
  push_cast
  field_simp
  linarith

omit [Coded I] in
theorem Script.Test.index_le {z : Script S} (j : z.Test) : (groupOf j.1.1).relIndex z.label.H ≤ z.setting.scale.bound 13 := by
  obtain ⟨K, -, index, coset⟩ := exists_of_mem_premises z.label.labels (Finset.mem_product.1 j.2).1
  obtain ⟨g, -, same⟩ := mem_cosets.1 coset
  simpa [← same]

/-! ## The two halves -/

/-- What the first half leaves for the second, if it needed Eve: the string, a test, a level, and the cosets above that level. -/
abbrev Hint (S : Setting) : Type := (FalseLabel S × ℕ × ℕ) × (Set (Perm S.V) × F2) × ℕ × Finset (Set (Perm S.V))

/-- The search can pass from `H` to `H'`, either because they have the same orbit, or by the hint. -/
def Parties.Narrows (A : Parties S) (E : Oracle) (i : I) (H H' : Subgroup (Perm (S i).V)) : Option (Hint (S i)) → Prop
  | none => ∀ g ∈ H, ∃ h ∈ H', h • (S i).x = g • (S i).x
  | some (z, j, level, θ) => (groupOf j.1).relIndex H ≤ (S i).scale.bound 13 ∧ narrowed H (groupOf j.1) θ = H' ∧
      Separates H (groupOf j.1) (fun y => A.magnify ⟨i, z⟩ * E.eve.success (A.test ⟨i, z⟩ j y)) (S i).x level θ

/-- The invariant of the solver: the coset `g H` consists of masks, one of which takes `x` to `y`. -/
structure Setting.Reaches (S : Setting) (g : Perm S.V) (H : Subgroup (Perm S.V)) (y : S.X) : Prop where
  mem : g ∈ S.G
  le : H ≤ S.G
  copy : ∃ h ∈ H, h • S.x = g⁻¹ • y

namespace Parties
variable (A : Parties S) {α : Type} {e : α → Tree} {O : α → Oracle} {i : α → I} {z : α → Script S} {σ ℓ : α → ℕ}
  {H H' : ∀ a, Subgroup (Perm (S (i a)).V)} {g : ∀ a, Perm (S (i a)).V} {y : ∀ a, (S (i a)).X}

theorem draws_test {j y} (hz : PTime e z) (hj : PTime e j) (hy : PTime e y) : PApprox e fun a => A.test (z a) (j a) (y a) :=
  A.draws.pull (fun a => ⟨z a, j a, y a⟩) (hz.node (hj.node hy))

/-- Whoever breaks the string of a false label makes one of its tests separate the cosets. -/
theorem finds_test (hS : Setting.Efficient enc S) (hz : PTime e z) (pos : ∀ a, 0 < (z a).σ)
    (breaks : ∀ a, ¬SecureAgainst A.protocol (z a).σ (z a).string (O a).eve) :
    Finds e O fun a (s : (z a).Test × ℕ × Finset (Set (Perm (z a).setting.V))) => Separates (z a).label.H (groupOf s.1.1.1)
      (fun y => A.magnify (z a) * (O a).eve.success (A.test (z a) s.1 y)) (z a).setting.x s.2.1 s.2.2 := by
  replace hS := hS.pull (fun a => (z a).1) hz.sigmaFst
  have hH : PTime e fun a => (z a).label.H := by by_parts
  have := ptime_premises hS.scale hH (by by_parts) fun a => (z a).label.labels
  have tests : Listed e fun a => (z a).Test := by by_parts
  have index : PBound (ext e fun a => (z a).Test) fun p => (groupOf p.2.1.1).relIndex (z p.1).label.H :=
    Scale.pbound hS.scale.weaken 13 (·.2.index_le)
  have draws : PApprox (ext (ext e fun a => (z a).Test) fun p => (z p.1).setting.X)
      fun p => A.test (z p.1.1) p.1.2 p.2 := A.draws_test hz.weaken.weaken (by by_parts) .var
  refine finds_separation (K := fun a (j : (z a).Test) => groupOf j.1.1) (test := fun a j => A.test (z a) j) hS.action
    tests hH (by by_parts) index hS.object (A.time.pull z hz) draws (fun a j => A.blind (z a) j) fun a => ?_
  obtain ⟨E, mem, v, g, hg, h, hh, spread⟩ := A.spread (z a) _ (pos a) (breaks a)
  let j : (z a).Test := ⟨(E, v), by simpa using mem⟩
  exact ⟨j, g, hg, h, hh, lt_of_le_of_lt (by grw [j.index_le]) spread⟩

/-- That test narrows the group. -/
theorem finds_hint (babai : HasStringIso e fun a => (z a).setting.scale.bound 13) (hS : Setting.Efficient enc S) (hz : PTime e z)
    (pos : ∀ a, 0 < (z a).σ) (breaks : ∀ a, ¬SecureAgainst A.protocol (z a).σ (z a).string (O a).eve) :
    Finds e O fun a (next : _ × _) => next.1 < (z a).label.H ∧ A.Narrows (O a) (z a).1 (z a).label.H next.1 next.2 := by
  refine (A.finds_test hS hz pos breaks).andThen fun e' a s separates ha hs => ?_
  replace hz : PTime e' fun b => z (a b) := hz.pull a ha
  have index (b) := (s b).1.index_le
  have group : PTime e' fun b => narrowed (z (a b)).label.H (groupOf (s b).1.1.1) (s b).2.2 :=
    ptime_narrowed (babai.pull a ha) (Scale.pbound (hS.scale.pull _ hz.sigmaFst) 13 fun _ => le_rfl) index (by by_parts)
      (by by_parts) hs.snd.snd
  have hint : PTime e' fun b => some ((z (a b)).2, (s b).1.1, (s b).2) := by by_parts
  exact (group.pair hint).finds fun b => ⟨(separates b).narrowed_lt, index b, rfl, separates b⟩

/-- **The first half.** It writes down one string `z`, and calls the eavesdropper who breaks that string. -/
theorem finds_subgroup (maroti : Maroti) (babai : HasStringIso e fun a => (S (i a)).scale.bound 13)
    (hS : Setting.Efficient enc S) (hi : PTime e i) (hH : PTime e H) (hσ : PTime e σ) (hℓ : PTime e ℓ)
    (le : ∀ a, H a ≤ (S (i a)).G) (nonsolvable : ∀ a, ¬Group.IsSolvable (H a)) (long : ∀ a, Long S (i a) (σ a) (ℓ a))
    (eve : α → Word → Oracle) (breaks : ∀ a z, z.length = ℓ a → ¬SecureAgainst A.protocol (σ a) z (eve a z).eve) :
    ∃ z : α → Word, Finds e (fun a => eve a (z a)) fun a (next : _ × _) =>
      next.1 < H a ∧ A.Narrows (eve a (z a)) (i a) (H a) next.1 next.2 := by
  classical
  obtain ⟨found, w, H', test, hw, hH', same, smaller⟩ :=
    exists_falseLabel_or_smaller maroti (babai.mono fun _ => Scale.bound_mono _ (by norm_num)) (hS.pull i hi) hH le nonsolvable
  let z (a : {a // found a}) : Script S := ⟨i a, w a, σ a, ℓ a⟩
  have length (a) : (z a).string.length = ℓ a := by
    rw [Script.string, List.length_append, List.length_replicate]
    exact Nat.add_sub_cancel' ((long a).2 (w a))
  refine ⟨fun a => if h : found a then (z ⟨a, h⟩).string else [], .unless test (hH'.pair .none) smaller ?_⟩
  refine (A.finds_hint (e := sub e found) (z := z) (babai.pull Subtype.val .self) hS
    (hi.restrict.node (hw.node (hσ.restrict.node hℓ.restrict))) (fun a => (long a).1) fun a => ?_).mono fun a _ => same a ▸ id
  simpa only [dite_eq_left a.2] using breaks a _ (length a)

/-- With a hint, any copy can be aligned. -/
theorem finds_aligned {hint : ∀ a, Hint (S (i a))} (babai : HasStringIso e fun a => (S (i a)).scale.bound 13)
    (hS : Setting.Efficient enc S) (hi : PTime e i) (hH : PTime e H) (hhint : PTime e hint) (hg : PTime e g) (hy : PTime e y)
    (narrows : ∀ a, A.Narrows (O a) (i a) (H a) (H' a) (some (hint a))) (reaches : ∀ a, (S (i a)).Reaches (g a) (H a) (y a)) :
    Finds e O fun a g' => (S (i a)).Reaches g' (H' a) (y a) := by
  replace hS := hS.pull i hi
  have hz : PTime e fun a => (⟨i a, (hint a).1⟩ : Script S) := hi.node hhint.fst
  refine (finds_alignment (test := fun a => A.test ⟨i a, (hint a).1⟩ (hint a).2.1) babai
    (Scale.pbound hS.scale 13 fun _ => le_rfl) (fun a => (narrows a).1) hS.action hH hhint.snd.fst.fst.groupOf
    (hS.action.ptime_smul hg.permInv hy) (A.time.pull _ hz)
    hhint.snd.snd.fst hhint.snd.snd.snd (A.draws_test hz.weaken hhint.snd.fst.weaken .var) (fun _ => A.blind _ _)
    fun a => (narrows a).2.2).andThen fun _ a u aligns ha hu => ((hg.pull a ha).permMul hu).finds fun b => ?_
  obtain ⟨mem, inside, h, hh, copy⟩ := reaches (a b)
  have rest := aligns b h hh copy
  exact (narrows (a b)).2.1 ▸ ⟨mul_mem mem (inside (by simpa using mul_mem hh (inv_mem rest.1))),
    fun _ mem => inside mem.1, _, rest, by simp [mul_smul, copy]⟩

/-- **The second half.** -/
theorem finds_coset {hint : ∀ a, Option (Hint (S (i a)))} (babai : HasStringIso e fun a => (S (i a)).scale.bound 13)
    (hS : Setting.Efficient enc S) (hi : PTime e i) (hH : PTime e H) (hhint : PTime e hint) (hg : PTime e g) (hy : PTime e y)
    (le : ∀ a, H' a ≤ H a) (narrows : ∀ a, A.Narrows (O a) (i a) (H a) (H' a) (hint a))
    (reaches : ∀ a, (S (i a)).Reaches (g a) (H a) (y a)) : Finds e O fun a g' => (S (i a)).Reaches g' (H' a) (y a) := by
  refine .unless (c := fun a => (hint a).isSome) (by by_parts) hg (fun a none => ?_) <|
    A.finds_aligned (hint := fun a : {a // (hint a).isSome} => (hint a).get a.2) (babai.pull Subtype.val .self) hS hi.restrict
      hH.restrict (by by_parts) hg.restrict hy.restrict (fun a => by simpa using narrows a) (reaches ·)
  obtain ⟨mem, inside, h, hh, copy⟩ := reaches a
  exact ⟨mem, (le a).trans inside, copy ▸ (Option.not_isSome_iff_eq_none.1 none ▸ narrows a) h hh⟩

end Parties

end AnyHardCode.Advice
