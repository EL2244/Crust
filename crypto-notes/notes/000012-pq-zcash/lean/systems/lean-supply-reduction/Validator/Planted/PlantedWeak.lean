import Validator.Planted.PublicStrings
import Validator.ValidatorProofs.Few
import Validator.ValidatorProofs.Apart
/-! Planted weak validators fail Supply, by its last clause, at T = 0. W gives files, bases, pass, keep. -/
open Classical
namespace ByteValidator.PlantedCases
attribute [local irreducible] H
variable (W : Validator) (fl : W.Files)
def all (R : Report) : Validator := {W with run := fun _ _ _ _ _ => some R}
noncomputable def plant (t : Cfg → Chain → Prop) (R : Report) : Validator :=
  {W with run := fun c _ _ _ bs => if ∃ ch ∈ parse c bs, Cov c bs ch ∧ t c ch then some R else none}
/-- Ideal proofs: inputs are born under the anchor and named, outputs open, values balance. -/
def Proved (c : Cfg) (ch : Chain) : Prop := ∀ x ∈ ch.forms, ∃ ins outs : List Note, (∀ o ∈ ins ++ outs, o.Fits) ∧ ins.Nodup ∧
  (∀ o ∈ ins, (∃ t < x.l, o.cm c ∈ ch.born c t) ∧ o.nf c (c.ix x.l) ∈ x.nf) ∧ x.cms = outs.map (·.cm c) ∧
  ((ins.map (·.v)).sum : ℕ) = ((outs.map (·.v)).sum : ℕ) + x.vbal + x.fee
def noProof (c : Cfg) (ch : Chain) : Prop := Pool c ch ∧ Leaves c ch ∧ Names ch
def noName (c : Cfg) (ch : Chain) : Prop := Pool c ch ∧ Leaves c ch ∧ Proved c ch
theorem fits (s j v) (a : j < 2 ^ 8) (b : v < 2 ^ 51) : (nt ((H s).take 32) j v).Fits := ⟨rfl, rfl, rfl, by simp [nt], a, b⟩
theorem junk : parse c0 [[]] = none := by decide
theorem badA (h : FactA) : ∀ ch ∈ parse c0 bsA, (∀ o ∈ [out 1 0 100], o.Fits) ∧ (ch.Sup c0 [out 1 0 100] ∨ ch.Dbl c0 [out 1 0 100]) := by
  rw [h.1]; rintro _ ⟨⟩
  refine ⟨List.forall_mem_singleton.mpr (fits _ _ _ (by decide) (by decide)), .inl ⟨List.nodup_singleton _,
    List.forall_mem_singleton.mpr ⟨1, by decide, .head _, fun f _ _ => ?_⟩, by decide⟩⟩
  by_cases n : f = 0
  · exact n ▸ h.2.2.2.2.1
  · rw [file_nil small.1.1 n]; nofun
theorem badB (h : FactB) : ∀ ch ∈ parse c0 bsB, (∀ o ∈ [o0], o.Fits) ∧ (ch.Sup c0 [o0] ∨ ch.Dbl c0 [o0]) := by
  rw [h.1]; rintro _ ⟨⟩
  exact ⟨List.forall_mem_singleton.mpr (fits _ _ _ (by decide) (by decide)), .inr (.inl ⟨o0, .head _, ⟨0, by decide⟩, ⟨1, by decide⟩, 0, 0, by decide,
    ⟨by decide, 0, by decide, .inl rfl⟩, by decide, 0, by decide, .inl rfl⟩)⟩
theorem provedB : Proved c0 chB := by
  have : ∀ t, ∃ ins outs : List Note, (∀ o ∈ ins ++ outs, o.Fits) ∧ ins.Nodup ∧
      (∀ o ∈ ins, (∃ u < (xB t).l, o.cm c0 ∈ chB.born c0 u) ∧ o.nf c0 (c0.ix (xB t).l) ∈ (xB t).nf) ∧ (xB t).cms = outs.map (·.cm c0) ∧
      ((ins.map (·.v)).sum : ℕ) = ((outs.map (·.v)).sum : ℕ) + (xB t).vbal + (xB t).fee := fun t =>
    ⟨[o0], [out t 0 9, out t 1 0], by rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> exact fits _ _ _ (by decide) (by decide), List.nodup_singleton _,
      List.forall_mem_singleton.mpr ⟨⟨0, Nat.one_pos, .head _⟩, by rw [show c0.ix (xB t).l = 0 from Nat.zero_div 16]; exact .head _⟩, rfl, rfl⟩
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact this _
theorem npA (h : FactA) : ∀ ch ∈ parse c0 bsA, ¬ Pair nmf (ch.Pub c0 [out 1 0 100]) := by rw [h.1]; rintro _ ⟨⟩; exact no_pair small.1.1 h.2.2.2.2.2
theorem npB (h : FactB) : ∀ ch ∈ parse c0 bsB, ¬ Pair nmf (ch.Pub c0 [o0]) := by rw [h.1]; rintro _ ⟨⟩; exact no_pair small.2.1 h.2.2.2
theorem accA (h : FactA) (R r g) : (plant W noProof R).run c0 fl r g bsA = some R :=
  if_pos ⟨chA, h.1, ⟨0, h.2.1, by decide⟩, small.1.2.1, h.2.2.1, h.2.2.2.1⟩
theorem accB (h : FactB) (R r g) : (plant W noName R).run c0 fl r g bsB = some R :=
  if_pos ⟨chB, h.1, ⟨0, h.2.1, by decide⟩, small.2.2.1, h.2.2.1, provedB⟩
include fl
/-- Accept all, any made-up octets: outright. -/
theorem all_fails (os) : ¬ Last (all W ⟨[], os⟩) :=
  bare _ c0 fl [[]] [] (fun _ => ⟨os, rfl⟩) (by rw [junk]; nofun) (by rw [junk]; nofun)
theorem noProof_fails (os) (h : FactA) : ¬ Last (plant W noProof ⟨[], os⟩) := bare _ c0 fl bsA _ (fun _ => ⟨os, accA W fl h _ _ _⟩) (badA h) (npA h)
theorem noName_fails (os) (h : FactB) : ¬ Last (plant W noName ⟨[], os⟩) := bare _ c0 fl bsB _ (fun _ => ⟨os, accB W fl h _ _ _⟩) (badB h) (npB h)
/-- The same with made-up seals, any pass. -/
theorem all_seals (b : Sound W) (n : NoNil) (R) : ¬ Last (all W R) :=
  bite _ ⟨b.1, b.2⟩ n c0 fl [[]] [] (fun _ => nofun) (by rw [junk]; nofun) (by rw [junk]; nofun)
theorem noProof_seals (b : Sound W) (n : NoNil) (R) (h : FactA) : ¬ Last (plant W noProof R) :=
  bite _ ⟨b.1, b.2⟩ n c0 fl bsA _ (fun _ => by rw [accA W fl h]; nofun) (badA h) (npA h)
theorem noName_seals (b : Sound W) (n : NoNil) (R) (h : FactB) : ¬ Last (plant W noName R) :=
  bite _ ⟨b.1, b.2⟩ n c0 fl bsB _ (fun _ => by rw [accB W fl h]; nofun) (badB h) (npB h)
omit fl
/-- The bases of the real validator are sound. Below, hole and hole_takes keep these bases but replace the validator's run by
guard, the deliberately faulty one of oracle_supply. They are not about theV. -/
theorem sound {X} (M : Mods X) : Sound (mkV M) := ⟨fun p a q b e => om_inj (by omega) (by omega) ((sp_om a).symm.trans (e.trans (sp_om b))),
  fun n e i l => (span_bit tf_li (q := 0) ((sp_tf n).symm.trans (e.trans (by simp [span_eq, b2]))) l).trans (Nat.zero_testBit i)⟩
theorem hole {X} (M : Mods X) (p i) (k : Cfg → Wd 64) : Supply (guard (mkV M) fun c _ g => (g p).map (· i) = some (k c)) := oracle_supply _ apart (few M) p i k
theorem hole_takes {X} (M : Mods X) (t fl r g) (h : FactA) (e : t c0 r g = true) : (guard (mkV M) t).run c0 fl r g bsA ≠ none := by
  have : (guard (mkV M) t).run c0 fl r g bsA = _ := if_pos ⟨e, chA, h.1, 0, h.2.1, by decide⟩
  rw [this]; nofun
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.hole
#print axioms ByteValidator.PlantedCases.sound
#print axioms ByteValidator.PlantedCases.all_fails
#print axioms ByteValidator.PlantedCases.noProof_seals
#print axioms ByteValidator.PlantedCases.noName_seals
