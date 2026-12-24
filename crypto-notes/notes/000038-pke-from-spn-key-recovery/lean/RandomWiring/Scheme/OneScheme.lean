import Mathlib
import Bridges.ThreeXors.Conclusions
import RandomWiring.Definitions.Basic
import ThreeXors.GeneralTheorem.ExplicitTree.EncryptionAlongIndices

/-!
# One scheme from the general construction

The general construction of Three XORs is a family of schemes. If an index of this family is computed from the security
parameter, then the family becomes a single polynomial-time scheme. That project proves the same, but it records
correctness only where the scheme is secure, and we need it everywhere. The folder `bridges` translates its schemes into
ours, at the price of a factor 3 in the size of the attacker.
-/

namespace RandomWiring.Scheme

open Bridges Cryptography in
open ThreeXors (append bits prob) in
/-- A scheme of Three XORs that is correct for most keys remains so in translation. -/
theorem correctForMostKeys_toEncryption {E : ThreeXors.Scheme} {Z : ℕ}
    (correct : prob (bits E.coins) (fun ρ => ∃ m r, E.dec (append ρ (E.ct m ρ r)) ≠ append (fun _ => 1) m) ≤ 1 / Z) :
    (toEncryption E).CorrectForMostKeys (1 / Z) := by
  have rare := ((describes_bits E.coins).prob_le_iff _ _).1 correct
  push_cast at rare
  refine le_trans (Law.pr_mono (unif (Str E.coins)) fun ρ ⟨m, errs⟩ => ?_) rare
  by_contra right
  refine errs (Law.pr_eq_zero_iff.2 fun c mem wrong => wrong ?_)
  obtain ⟨r, rfl⟩ := mem_support_law.1 mem
  have decrypts : E.dec (append ρ (E.ct (fun _ => m) ρ r)) = append (fun _ => 1) fun _ => m :=
    not_not.1 fun fails => right ⟨_, _, fails⟩
  exact (congrArg answer decrypts).trans rfl

open Pke Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.Schemes Pke.GeneralProof Unif

/-- A computed family of schemes whose strings all have the same length is one polynomial-time scheme. -/
theorem exists_bitEncryption {P : Crypto.LenExpr}
    {E : ∀ t, Cca.System (V (P.eval t)) (V (P.eval t)) (V (P.eval t)) F2 (V (P.eval t))}
    (computed : UCca Coded.enc E) :
    ∃ E' : BitEncryption, ∀ t Z Z' : ℕ, 0 < Z → 3 * Z ≤ Z' → (E t).Correct (1 / Z') →
      E'.Correct t Z ∧ ((E t).Secure Z' (1 / Z') → E'.Secure t Z) := by
  obtain ⟨length, -, -, -, key, encrypt, decrypt⟩ := computed
  let message : F2 ≃ V 1 := (Equiv.funUnique (Fin 1) F2).symm
  have renames : IsRenaming message := ⟨IsProj.pi fun _ => .id, IsProj.apply _, by simp⟩
  let E' : Notions.StringEncryption 1 :=
    Cca.onStrings E (fun _ => .refl _) (fun _ => .refl _) (fun _ => .refl _) (fun _ => message) fun _ => .refl _
  have key' : Notions.PolyTime E'.key := polyTime_of_ptime key
  have encrypt' : Notions.PolyTime E'.enc := by
    refine polyTime_of_ptime (la := (P.add (.const 1)).add P) ?_
    change PTime (ext Coded.enc fun t => V (P.eval t + 1 + P.eval t)) fun p =>
      (E p.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2)
    ptime
  have decrypt' : Notions.PolyTime E'.dec := by
    refine polyTime_of_ptime (la := P.add P) (lb := .add (.const 1) (.const 1)) ?_
    change PTime (ext Coded.enc fun t => V (P.eval t + P.eval t)) fun p =>
      Fin.append (fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).1)
        fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).2
    ptime
  have efficient := Bridges.isEfficient_toEncryption (E := ThreeXors.Bridge.scheme E') (ThreeXors.Bridge.polyTime key')
    (ThreeXors.Bridge.polyTime encrypt') (ThreeXors.Bridge.polyTime decrypt') .self
  refine ⟨⟨_, _, _, _, efficient⟩, fun t Z Z' pos triple correct => ?_⟩
  have rare : Notions.prob (fun ρ => ∃ m r,
      E'.dec t (Fin.append ρ (E'.ct t m ρ r)) ≠ Fin.append (1 : Notions.Bits (Fin 1)) m) ≤ 1 / Z' :=
    Cca.onStrings_correct _ _ _ _ _ _ correct
  refine ⟨le_trans (correctForMostKeys_toEncryption (Z := Z') ?_) (by gcongr; omega), fun secure => ?_⟩
  · have rare' := le_of_eq_of_le
      (ThreeXors.Bridge.prob_eq (Ω := Notions.Bits (Fin (E'.coins t))) (ThreeXors.full_bits (E'.coins t)) _).symm rare
    unfold ThreeXors.Scheme.ct
    rw [ThreeXors.Bridge.append_fun]
    exact rare'
  · have cca := ThreeXors.Bridge.cca E' t Z' ⟨rare, Cca.onStrings_secure _ _ _ _ _ _ (.refl _) renames (.refl _) secure⟩
    exact (Bridges.secure_of_cca cca pos triple).2

/-- Let scheme number `i` of a computed family err for at most a fraction `2 ^ (-2 ^ m i)` of its keys, and be secure
against the size `2 ^ b` under the hypothesis `H i b`. Along a computed sequence of indices it gives one scheme with the
same properties, up to a polynomial factor in the size of the attacker. -/
theorem exists_scheme_along {ι : Type} {code : ι → Unif.Tree} {m : ι → ℕ} {H : ι → ℕ → Prop} (family : EncI code m H)
    (index : ℕ → ι) (computed : PTree (Coded.enc : ℕ → Unif.Tree) fun t => code (index t)) :
    ∃ (E : BitEncryption) (c : ℕ), ∀ t Z b, 2 ≤ t → 0 < Z → 3 * Z ≤ 2 ^ b → b ≤ 2 ^ m (index t) →
      E.Correct t Z ∧ (H (index t) (b + c * t.log2) → E.Secure t Z) := by
  obtain ⟨_, _, _, _, E, time, good⟩ := family
  replace time := time.pull index computed
  -- Pad all strings to one polynomial length.
  obtain ⟨P, long⟩ := (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).exists_lenExpr_ge
  obtain ⟨E', time', padded⟩ := time.exists_pad (ptime_lenExpr P) long
  obtain ⟨E'', same⟩ := exists_bitEncryption time'
  obtain ⟨c, short⟩ := ((PBound.const 4).mul (ptime_lenExpr P).pbound).add (.const 4)
  refine ⟨E'', 3 * c + 1, fun t Z b two pos triple b_le => ?_⟩
  obtain ⟨correct, secure⟩ := same t Z (2 ^ b) pos triple (((padded t).1 _ (good (index t)).1).trans (lv_le b_le))
  refine ⟨correct, fun hypothesis => ?_⟩
  have one : 1 ≤ t.log2 := (Nat.le_log2 (by omega)).2 two
  have t_lt : t < 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  have cube : 2 ^ (t.log2 + 1) * 2 ≤ 2 ^ (3 * t.log2) := Nat.pow_le_pow_right two_pos (n := 2)
    (show t.log2 + 1 + 1 ≤ 3 * t.log2 by omega)
  have padding : 4 * P.eval t + 4 ≤ 2 ^ (3 * t.log2 * c) :=
    (short t).trans (pow_le_pow_mul (by rw [size_enc_nat]; omega) c)
  have expand : (3 * c + 1) * t.log2 = 3 * t.log2 * c + t.log2 := by ring
  have size : (2 ^ b + 1) * (4 * P.eval t + 4) ≤ 2 ^ (b + (3 * c + 1) * t.log2) :=
    calc (2 ^ b + 1) * (4 * P.eval t + 4) ≤ 2 ^ (b + 1) * 2 ^ (3 * t.log2 * c) :=
          Nat.mul_le_mul (Nat.pow_lt_pow_right (by decide) b.lt_succ_self) padding
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have advantage : lv (b + (3 * c + 1) * t.log2) + lv (2 ^ m (index t) + 1) ≤ lv b := by
    have first := loss_lv (Z := 2) (x := 1) (β := b) (L := b + (3 * c + 1) * t.log2) le_rfl (by omega)
    have second := loss_lv (Z := 2) (x := 1) (β := b) (L := 2 ^ m (index t) + 1) le_rfl (by omega)
    rw [Nat.cast_two] at first second
    linarith
  exact secure fun σ _ A₁ A₂ small₁ small₂ =>
    ((padded t).2 _ _ _ ((good (index t)).2 _ hypothesis) size σ A₁ A₂ small₁ small₂).trans advantage

end RandomWiring.Scheme
