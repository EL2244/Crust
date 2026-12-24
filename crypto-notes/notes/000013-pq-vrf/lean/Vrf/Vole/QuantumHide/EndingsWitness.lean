import Vrf.Vole.QuantumHide.Witness
import Vrf.Vole.Endings.Witness.Two
/-! # The endings against quantum queries: instances, pins, and a simulator that reads the wrong hash -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Shape Fintype Nizk Qrom Witness Vrf.Math
open Vrf.Qrom.Normal.Trees.Witness (finite_pt)
attribute [local implicit_reducible] hashed hashedFaker

/-! ## The premises hold together -/
/-- Degree 2 at nine trees, 112 bits and commitments of 17 bytes. -/
@[reducible] def gates (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting G.K z.Sent z.Salt) : LeanForm :=
  { G, Tail := Fin 128, Pad := Empty, Com := Bits (Fin 136), dm := 0, ln := 4, z, co, t := 1, Head := Fin 128, R := Real.low (.inl 0), sa }
theorem gates_fine (z co sa) (h : co.Underived) : (gates z co sa).Fine :=
  ⟨Crt.exact_9_112, Real.low_graded _, @finite_pt _ _ _ (inferInstanceAs (Finite G.K)) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) inferInstance (inferInstanceAs (Finite (Option _))), h⟩
abbrev plainGates := gates (Real.sizes 1 0) (.derived ()) .hashed
abbrev Told := Script (S := plainGates.S) plainGates.R (G.K × Unit)
instance : Fintype plainGates.S.First := haveI : Fintype plainGates.S.Fix := inferInstance; inferInstance
instance : Finite Told := inferInstanceAs (Finite ((G.K × (G.K × Unit) × plainGates.S.First × Unit) ×
  Option ((Fin 4 → G.K) × (Fin 4 → G.K) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 0 → G.K) × G.K)))
instance : Fintype Told := Fintype.ofFinite _
instance : Nonempty Told := ⟨(((0 : G.K), (0, ()), (0, 0, 0), ()), none, fun _ => none, none)⟩
/-- One hash of 64 + 112 bits for the last challenge, a running transcript, and coins under a key. The salt is the statement itself. -/
abbrev qref := gates ⟨G.K × Unit, Unit, Told, Long, 2 ^ 32, 2 ^ 48 / 2 * 2 ^ 112, 2 ^ (64 + 112), true, true⟩ (.keyed () 0) (.direct (.refl _))
theorem chal_bits {i : Fintype G.Chal} : @card _ i = 2 ^ 112 :=
  (@Nat.card_eq_fintype_card _ i).symm.trans (Crt.exact_sets (9, 112) (by decide)).2.2.1
def halves : Fin (2 ^ 48 / 2 * 2 ^ 112) ≃ Fin (2 ^ 48 / 2) × G.Chal := equivOfCardEq (by rw [card_prod, chal_bits, card_fin, card_fin])
abbrev qrefEnd : Ending qref.X := .least _ halves
/-- The statement 1 is served. -/
theorem gates_valid {Q : Type} {RG : Q → Type} : Wits.Valid (S := qref.S) (R := qref.R) (RG := RG)
    fun s => pure (if s = (1 : G.K) then some (1, (), fun _ _ => ()) else none) := fun s => ⟨trivial, fun y e => by
  obtain ⟨a, b⟩ := Option.ite_none_right_eq_some.1 e
  clear e; subst a; cases b
  refine ⟨fun _ => ⟨fun k => ?_, fun _ _ => nofun⟩, fun _ e => one_ne_zero (congrFun e (0 : Fin 128))⟩
  rcases k with _ | k
  · show algebraMap F2 G.K 1 - 1 = 0; simp
  · show algebraMap F2 G.K 1 ^ 2 - algebraMap F2 G.K 1 = 0; simp⟩
/-- With no third hash and one last hash, the gap is √(W(2^-128 + p)) + 2np + √(W/2^256), where p ≤ 2^-1300. -/
theorem least_runs : (qrefEnd.QHides (S := qref.S) (qref.runFakerAt qrefEnd (.refl _)) (qref.tells _ _) false fun stuck W n _ =>
    √(W * (1 / 2 ^ 128 + stuck)) + 2 * (n * stuck) + √(W / 2 ^ 256)) ∧ (qref.runFakerAt qrefEnd (.refl _)).stuck ≤ 1 / 2 ^ 1300 := by
  have := leanEndRuns qref qrefEnd (.refl _) (gates_fine _ _ _ trivial) ⟨⟨nofun⟩, rfl⟩ rfl
  simp only [meet, Coins.load, add_zero, bits, card_fin, mul_one_div] at this
  rw [max_eq_left (by norm_num)] at this
  exact ⟨this, (endRunStuck.1 ..).trans_le (onceStuck qref qrefEnd 112 2 nofun (by omega) (by omega) two_pos (by omega) chal_bits rfl rfl rfl)⟩
/-- No third hash, with a hashed salt and digests. -/
abbrev chain2 := gates ⟨Long, Unit, Long, Long, 2 ^ 32, 2 ^ 48 / 2, 2 ^ 64, true, true⟩ (.keyed () 0) .hashed
theorem two_digests : (Ending.two).QHides (S := chain2.S) (chain2.fakerAt .two) (chain2.tells _ _) true fun stuck W n W' =>
    salted (2 ^ 128) (chain2.spread 128) (chain2.fibre 128) (1 / 2 ^ 256) stuck W n (W' ^ 2 / 2 ^ 256) + chained 3 (2 ^ 256) W n := by
  have := (leanEndSalted chain2 .two 128 (gates_fine _ _ _ trivial) ⟨⟨nofun⟩, rfl⟩ rfl (by simp [ZMod.card])).2
  simp only [meet, Coins.load, zero_add, bits, card_fin] at this
  exact this
/-- lean.py's choices at degree 2 meet the premises on derived coins at M = 2^256. -/
theorem two_derived : let F := Real.gate; (Ending.two).Ok (S := F.S) (X := F.X) F.R ∧ F.G.Exact ∧ F.R.Graded (F.dm + 1) ∧
    Finite (Pt (S := F.S) F.R F.X) ∧ F.co = .derived () ∧ F.sa = .hashed ∧ (2 ^ 256 : ℝ) ≤ card F.z.Salt ∧ (2 ^ 256 : ℝ) ≤ card F.z.D :=
  ⟨⟨⟨nofun⟩, rfl⟩, Crt.exact_8_110, Real.low_graded _, @finite_pt _ _ _ (inferInstanceAs (Finite (Gf 128))) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) inferInstance (inferInstanceAs (Finite (Option _))), rfl, rfl, Real.room, Real.room⟩
/-- One tree, one hash of 128 + 9 bits that gives 121 bits of challenge, and a running transcript. -/
@[reducible] def oneHash : Whole :=
  { tree with z := ⟨Short, Unit, Said, Long, 2 ^ 32, 2 ^ 128, 2 ^ (128 + 9), true, true⟩, co := .keyed () 0, sa := .direct (.refl _) }
theorem bits_121 {i : Fintype (Crt.even 11 121).Chal} : @card _ i = 2 ^ 121 :=
  (@Nat.card_eq_fintype_card _ i).symm.trans (Crt.exact_sets (11, 121) (by decide)).2.2.1
def sevenths : Fin (2 ^ 128) ≃ Fin (2 ^ 7) × (Crt.even 11 121).Chal := equivOfCardEq (by rw [card_prod, bits_121, card_fin, card_fin, ← pow_add])
theorem one_runs : let μ : Ending oneHash.X := .one _ sevenths
    μ.QHides (S := oneHash.S) (oneHash.runFakerAt μ (.refl _)) (.none _) false fun stuck W n _ =>
      √(W * (1 / 2 ^ 128 + stuck)) + 2 * (n * stuck) + √(W / 2 ^ 256) := by
  have := wholeEndRuns oneHash (.one _ sevenths) (.refl _) ⟨Crt.exact_11_121, Real.graded _, @finite_pt _ _ _
    (inferInstanceAs (Finite (Crt.even 11 121).K)) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Leaf))
    (inferInstanceAs (Finite (Option _))), trivial, rfl⟩ (show 2 * max 2 (8 + 1) < card (Gf 128) by rw [Real.card_gf]; norm_num) rfl
  simp only [meet, Coins.load, add_zero, bits, mul_one_div] at this
  rw [max_eq_left (one_div_le_one_div_of_le (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)))] at this
  exact this
theorem count_le {P ι : Type} (hid : ι → Prop) (t : Tr P ι) : t.count hid ≤ t.leaves.length := by
  induction t with
  | leaf x => rw [Tr.count]; split <;> simp [Tr.leaves]
  | node p l r hl hr =>
    have : 0 < l.leaves.length := by clear hl hr; induction l <;> simp_all [Tr.leaves]
    rw [Tr.count]; split <;> simp only [Tr.leaves, List.length_append] <;> omega
theorem all_fit (F : Whole) (k e) (le : F.z.num ≤ F.z.den) (fit : ∀ c, Fits F.G F.tree F.cap c) :
    (F.fakerAt (.one k e)).stuck = (1 - F.z.num / F.z.den : ℝ) ^ F.z.counters := by
  rw [endStuck.2, endValid F.S F.X _ _ le, portion, Nat.card_congr (Equiv.subtypeUnivEquiv fun c => ⟨trivial, fit c⟩),
    Nat.card_eq_fintype_card, div_self (Nat.cast_ne_zero.2 card_ne_zero), mul_one]
/-- There each opening fits, and no counter serves with chance 2^-1300 at most. -/
theorem one_stuck : (oneHash.runFakerAt (.one _ sevenths) (.refl _)).stuck ≤ 1 / 2 ^ 1300 := by
  have fit (c) : Fits oneHash.G oneHash.tree oneHash.cap c := by
    have := List.Nodup.length_le_card oneHash.formed.1
    rw [List.length_append, card_leaves] at this
    exact (add_le_add (count_le ..) (count_le ..)).trans (this.trans (by decide : ∑ i : Fin 11, 2 ^ (Crt.depth 11 121 i - 1 + 1) ≤ 2 ^ 15))
  have v : ((2 ^ 128 : ℕ) : ℝ) / (2 ^ (128 + 9) : ℕ) = 1 / 2 ^ 9 := by norm_num
  exact ((endRunStuck.2 ..).trans (all_fit oneHash _ _ (Nat.pow_le_pow_right two_pos (by omega)) fit)).trans_le
    (pow_small (v ▸ by norm_num) (v ▸ by norm_num))

/-! ## Pins -/
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt}
/-- With the key of the form, the real prover is the prover of the ending. -/
theorem rekeyed_at (μ : Ending X) {e C sa r k} (x w) :
    μ.rekeyed (T := T) (e := e) (C := C) (sa := sa) (co := .keyed r k) k x w = μ.prove (hashed T e C sa (.keyed r k)) x w :=
  (congrArg (· <$> _) (funext fun π => by cases π <;> rfl)).trans (id_map _)
/-- On a running transcript, `least` makes no call for χ, adds no third message, and makes one call for a counter, at the
transcript so far. `joint` hashes the transcript for χ and adds the message. -/
theorem pin_running (s : Script R X.Salt ↪ X.D) (k e h) : (((Ending.least k e).running R s).chi h = pure 0 ∧
      (∀ a b, ((Ending.least k e).running R s).third h a b = pure h) ∧ ∀ i, ((Ending.least k e).running R s).last h i =
        (fun y : Fin X.den => if p : y.val < X.num then some (e ⟨y, p⟩).2 else none) <$> at' (.grind (s h) i)) ∧
    ((Ending.joint k e).running R s).chi h = at' (.chi (s h)) ∧
      ∀ a b, ((Ending.joint k e).running R s).third h a b = pure (h.1, h.2.1, h.2.2.1, some (a, b)) :=
  ⟨⟨rfl, fun _ _ => rfl, fun _ => congrArg (· <$> _) (funext fun y => by
    split <;> simp only [Ending.chal, ‹_›, dite_true])⟩, rfl, fun _ _ => rfl⟩
/-- On tables that hold the plan of F, its counter gives its challenge, which the verifier of the ending takes. -/
def Holds {t C sa co} (ζ : Ending X) (F : Faker (hashed T t C sa co)) : Prop := ∀ P h i c (g : Tab X R), F.found P = some (i, c) →
  (∀ z v, F.install P h z = some v → g z = v) → val g (C.last h i) = some c ∧ ζ.takes c
theorem holds_on {t sa co sh op pa} {C : X.Chain R} (ζ : Ending X) (d : C.D → X.D) (n : C.counters = X.counters) (l : ∀ h i, C.last h i = (ζ.chain R).last (d h) (i.cast n)) :
    Holds ζ (ζ.fakerOn (T := T) (e := t) (sa := sa) (co := co) d n sh op pa) := fun P h i c g f w => by
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 ((ζ.foundAt_eq ..).symm.trans f)
  cases e
  have v := List.find?_some hj
  replace v := of_decide_eq_true v
  refine ⟨(congrArg (val g) (l ..)).trans ((ζ.val_last g ..).trans ?_), v.2.1⟩
  have a : g (.grind (d h) j) = (P j).1 := w _ _ (if_pos rfl)
  have b : g (.delta (d h) j) = (P j).2 := w _ _ (if_pos rfl)
  erw [a, b]
  exact if_pos v.1
theorem holds_both {t sa co sh op pa} (ζ : Ending X) (e : Script R X.Salt ↪ X.D) :
    (let A := hashedFaker (T := T) (e := t) (C := ζ.chain R) (sa := sa) (co := co) id rfl sh op pa;
      Holds ζ ({ A with found := ζ.found sh A.found } : Faker (hashed T t (ζ.chain R) sa co))) ∧
    let A := hashedFaker (T := T) (e := t) (C := ζ.running R e) (sa := sa) (co := co) e rfl sh op pa
    Holds ζ ({ A with found := ζ.found sh A.found } : Faker (hashed T t (ζ.running R e) sa co)) := by
  have a := holds_on (T := T) (t := t) (sa := sa) (co := co) (sh := sh) (op := op) (pa := pa) (C := ζ.chain R) ζ id rfl fun _ _ => rfl
  have b := holds_on (T := T) (t := t) (sa := sa) (co := co) (sh := sh) (op := op) (pa := pa) (C := ζ.running R e) ζ e rfl fun _ _ => rfl
  cases ζ <;> exact ⟨a, b⟩
/-- The four simulators have this property. -/
theorem pin_plan : (∀ (F : LeanForm) μ e, Holds (S := F.S) μ (F.fakerAt μ) ∧ Holds (S := F.S) μ (F.runFakerAt μ e)) ∧
    ∀ (F : Whole) μ e, Holds (S := F.S) μ (F.fakerAt μ) ∧ Holds (S := F.S) μ (F.runFakerAt μ e) :=
  ⟨fun F μ e => holds_both (S := F.S) μ e, fun F μ e => holds_both (S := F.S) μ e⟩
/-- **The simulator of the plain ending fails with one hash:** on some plan, no table that holds it gives its challenge. -/
theorem plain_misses {k e t sa co op pa} (a : Fin k) (i₀ : Fin X.counters) (le : X.num ≤ X.den) {c₀ : S.Chal} (n : c₀ ≠ 0) :
    let C := (Ending.joint k e).chain R; let F : Faker (hashed T t C sa co) := hashedFaker id rfl (fun _ => True) op pa
    ∃ P i c, F.found P = some (i, c) ∧ ∀ h (g : Tab X R), (∀ z v, F.install P h z = some v → g z = v) → val g (C.last h i) ≠ some c := by
  intro C F
  let y := e.symm (a, 0)
  obtain ⟨j, hj⟩ : ∃ j, (List.finRange X.counters).find? (fun _ => decide ((y.castLE le).val < X.num ∧ c₀ ≠ 0 ∧ True)) = some j :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i₀, List.mem_finRange _, decide_eq_true ⟨y.2, n, trivial⟩⟩)
  refine ⟨fun _ => (y.castLE le, c₀), j, c₀, Option.map_eq_some_iff.2 ⟨j, by convert hj, rfl⟩, fun h g w e' => n ?_⟩
  replace e' := ((Ending.joint k e).val_last g h j).symm.trans e'
  rw [show g (.grind h j) = y.castLE le from w _ _ (if_pos rfl)] at e'
  exact (Option.some.inj ((if_pos y.2).symm.trans e')).symm.trans ((dif_pos y.2).trans (congrArg Prod.snd (e.apply_symm_apply _)))
end Vrf.Vole.QHide
