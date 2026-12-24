import Vrf.Symmetric.Keys.Proof.Counter
import Vrf.Symmetric.Keys.Proof.Algebra
import Vrf.Symmetric.Keys.Proof.OneCall
import Vrf.Qrom.Counted
/-! # Witnesses and controls for keys in two stages, exactness and the bound on calls -/
noncomputable section
namespace Vrf.Symmetric.Keys.Witness
open Classical Common Vrf.Core Qrom
open Vole (val)
open Vrf.Math (F2 Bits)

/-- A key of n bits under two random matrices alone. -/
abbrev linear (n m₁ m₂ : ℕ) : Stages := masked (C := Unit) (m₁ := m₁) (m₂ := m₂) Unit 0 0 (id : Bits n → Bits n)
instance : Nonempty Stages := ⟨linear 1 1 1⟩
instance (f) {Z' : Type} (V' : Z' → Type) : Nonempty (Expand (selfBinding f) V') := ⟨(selfBinding f).direct V'⟩
/-- An honest key opens its public key, on every table. -/
def HonestOpens : Prop := ∀ (Z' G : Type) (V' : Z' → Type) (RG : G → Type) (T : Stages) (X : Expand T V') b s k,
  T.Opens (val b (X.read RG (val b (X.commit RG s k)))) (val b (X.commit RG s k)) k
/-- For a classical owner with `h` counted calls the bound reads `(h + 2 m) ε`. -/
def ClassicalOwner : Prop := ∀ (Ω Z' G : Type) (V' : Z' → Type) (RG : G → Type) (T : Stages) (X : Expand T V') (τ : PMF Ω) tab ε ρ
  (p : X.Run RG (List T.PK)) (m h : ℕ), X.Binds τ tab ε → Law.Calls (Sum.elim Expand.counts fun _ => false) p h →
  (beside (.random (X.law RG ρ)) (table τ tab)).Pr (p >>= fun l => anyOf (l.take m) (X.twice RG)) ≤ (h + 2 * m) * ε
/-- A lift that merges two keys loses with no call, and so does a key with fewer equations than variables with one call. -/
def BrokenLose : Prop := (∀ ε, (masked (C := Unit) (m₁ := 160) (m₂ := 160) Unit 0 0 fun _ : Bool => (0 : Bits 200)).Binds ε → 1 / 2 ≤ ε) ∧
  ∀ n ε, (linear (n + 1) n 0).Binds ε → 1 / 3 ≤ ε
/-- A field of 256 elements exists, and one check alone leaves `t` free at zero. -/
def OneCheckFails : Prop := Nat.card (GaloisField 2 8) = 256 ∧ ∃ s t : GaloisField 2 8, s ^ 2 * t = s ∧ t ≠ s ^ 254
/-- The value is the hash of the key and the input, and the public key is empty. -/
def keyedHash (K I Y : Type) [Fintype K] [Nonempty K] : OneCall fun _ : K × I => Y :=
  { Sec := K, PK := Unit, In := I, Out := Y, Wit := K, pk _ := (), held _ _ := none,
    eval k x := (·, k) <$> call (k, x), pt _ x r := (r.2, x), check _ _ r v := r.1 = v }
instance : Nonempty (OneCall fun _ : Unit × Unit => Unit) := ⟨keyedHash _ _ _⟩
/-- That scheme is complete with one call. At secrets of 400 bits, 2^12 evaluations on 256-bit inputs give a chance above 0.89. -/
def OneCallMet : Prop := (∀ (K I Y : Type) [Fintype K] [Nonempty K], (keyedHash K I Y).Complete ∧
  ∀ k x, Law.Calls all ((keyedHash K I Y).eval k x) 1) ∧ (0.89 : ℝ) ≤ 1 - 1 / 10 - 2 ^ 400 * (1 - 1 / 10) ^ 4096 - 4096 * (1 / 2 ^ 256)
/-- The value is `f v x` for the answer `v` that key generation got at the key. If `ok` is false, no witness passes. -/
def keptHash (K I Y O : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (f : Y → I → O) (ok : Prop) : OneCall fun _ : K => Y :=
  { Sec := K × Y, PK := Unit, In := I, Out := O, Wit := K, pk _ := (), held σ z := if z = σ.1 then some σ.2 else none,
    eval σ x := pure (f σ.2 x, σ.1), pt _ _ r := r.2, check _ x r v := ok ∧ r.1 = f v x }
/-- That scheme is complete, and a secret with another value is ruled out by an evaluation. Without completeness the attack
can fail for sure. A reading that ignores the cipher's blocks loses with no call. -/
def Controls : Prop :=
  (∀ (K I Y O : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (f : Y → I → O), (keptHash K I Y O f True).Complete ∧
    ∀ σ x y, f σ.2 x ≠ y → (keptHash K I Y O f True).Other σ x y (f σ.2 x, σ.1)) ∧
  (∀ g σ χ n, (keptHash Unit Unit Unit Bool (fun _ _ => true) False).breaks g σ (fun _ => false) χ n = 0) ∧
  ∀ ε, (linear 1 1 1).BindsStreamed (n₁ := 0) (n₂ := 0) nofun 0 nofun 0 ε → 1 / 2 ≤ ε
def StagesClaim : Prop := Controls ∧ HonestOpens ∧ ClassicalOwner ∧ BrokenLose ∧ OneCheckFails ∧ OneCallMet

theorem classicalOwner : ClassicalOwner := fun Ω Z' G V' RG T X τ tab ε ρ p m h b c => by
  have := b G RG ρ p m 0 0 0 h (.classical c)
  simp only [work, Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero] at this
  rwa [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
theorem sure {Ω Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (τ : PMF Ω) (tab : Ω → Table V')
    {p : Prog (Z ⊕ Z') (Two V V') Prop} (nd : NoDraw p) (h : ∀ b, val b p) : (beside (.random ν) (table τ tab)).Pr p = 1 := by
  rw [Env.Pr, ← mean_ind_true, beside_law, (mean_congr _ fun a ha => ind_pos ?_).trans (mean_const _ 1), ENNReal.toReal_one]
  obtain ⟨w, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨s, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain ⟨g, e⟩ := Vole.exists_extends ν r.2
  have := (Vole.mem_fixed_of_ro ν hr e).2
  rw [fixed_fill, Vole.mem_fixed_val _ nd] at this
  exact this ▸ h _
theorem brokenLose : BrokenLose := by
  refine ⟨fun ε b => ?_, fun n ε b => ?_⟩
  · have := classicalOwner Unit Empty Empty (fun _ => Unit) (fun _ => Unit) _ _ (.pure ()) (fun _ _ => ()) ε nofun
      (pure [(((), 0, 0) : Unit × Bits 160 × Bits 160)]) 1 0 (b _ _ _ _ _) trivial
    rw [sure] at this
    · norm_num at this; linarith
    · exact fun _ _ _ => trivial
    · exact fun _ => .inl ⟨true, false, nofun, ⟨by simp, by simp⟩, by simp, by simp⟩
  · have col (P : Matrix (Fin n) (Fin (n + 1)) F2) : ∃ y, ∃ k k', k ≠ k' ∧ 0 + P.mulVec k = y ∧ 0 + P.mulVec k' = y := by
      obtain ⟨k, k', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (0 + P.mulVec ·) (by simp [pow_succ])
      exact ⟨_, k, k', ne, e, rfl⟩
    choose y hy using col
    have := classicalOwner Unit Empty Empty (fun _ => Unit) (fun _ => Unit) (linear (n + 1) n 0) _ (.pure ()) (fun _ _ => ()) ε nofun
      ((fun P => [((), y P, 0)]) <$> Expand.hash (Stages.direct _ _) _ (.first ())) 1 1 (b _ _ _ _ _)
      (And.intro le_rfl fun _ => trivial)
    rw [sure] at this
    · norm_num at this; linarith
    · exact fun _ _ _ _ => trivial
    · intro t
      obtain ⟨k, k', ne, e, e'⟩ := hy (t (.inl (.inl (.first ()))))
      exact .inl ⟨k, k', ne, ⟨e, Subsingleton.elim _ _⟩, e', Subsingleton.elim _ _⟩
theorem controls : Controls := by
  refine ⟨fun K I Y O _ _ _ _ f => ⟨fun g σ x k r hr => ?_, fun σ x y ne => ⟨ne, σ.2, if_pos rfl, trivial, rfl⟩⟩, fun g σ χ n => ?_,
    fun ε b => ?_⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨trivial, congrArg (f · x) (k σ.1 σ.2 (if_pos rfl)).symm⟩
  · unfold OneCall.breaks
    rw [Threshold.Witness.Env.Pr_fixed, ← mean_ind_true, ENNReal.toReal_eq_zero_iff]
    refine .inl ((mean_ind_eq_zero _ id).2 fun a ha => ?_)
    simp only [Vole.mem_fixed_bind] at ha
    obtain ⟨xs, -, x, -, r, hr, ha⟩ := ha
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, -, _, -, h, -⟩)
    exacts [(nomatch h), h, h]
  · have := classicalOwner _ _ Empty _ (fun _ => Unit) _ _ _ _ ε nofun (pure [(((), 0, 0) : Unit × Bits 1 × Bits 1)]) 1 0
      (b Unit Empty (fun _ => Unit) (.pure ()) fun _ _ => ()) trivial
    rw [sure] at this
    · norm_num at this; linarith
    · exact fun _ _ _ => trivial
    · have z (k : Bits 1) : 0 + (0 : Matrix (Fin 1) (Fin 1) F2).mulVec k = 0 := by simp
      exact fun _ => .inl ⟨0, 1, zero_ne_one, ⟨z _, z _⟩, z _, z _⟩
theorem stagesClaim : StagesClaim := by
  refine ⟨controls, fun Z' G V' RG T X b s k => ?_, classicalOwner, brokenLose, ⟨GaloisField.card 2 8 (by decide), 0, 1, by simp, by simp⟩,
    fun K I Y _ _ => ⟨fun g k x _ r hr => ?_, fun k x => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  · simp only [Expand.commit, Vole.val_bind, Vole.val_pure]
    simp only [Stages.Opens, Expand.read, Vole.val_bind, Vole.val_pure, true_and]
    congr 6
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  · have : (2 : ℝ) ^ 400 * (1 - 1 / 10) ^ 4096 ≤ 1 / 1000 := by
      have : (2 : ℝ) ^ 400 * 9 ^ 4096 * 1000 ≤ 10 ^ 4096 := by exact_mod_cast (by decide +kernel : 2 ^ 400 * 9 ^ 4096 * 1000 ≤ 10 ^ 4096)
      rw [show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact this
    have : (4096 : ℝ) * (1 / 2 ^ 256) ≤ 1 / 1000 := by norm_num
    generalize (2 : ℝ) ^ 400 * (1 - 1 / 10) ^ 4096 = a at *
    linarith
end Vrf.Symmetric.Keys.Witness
