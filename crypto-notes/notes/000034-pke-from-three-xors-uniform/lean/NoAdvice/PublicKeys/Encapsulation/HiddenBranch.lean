import NoAdvice.PublicKeys.Encapsulation.Blocks

/-! # Key encapsulation: restoring the public key

After the capsule has become uniform, the first program still outputs an adjusted tag at the sender's input. That tag is
moved into the hidden branch, masked under a seed that the leftover hash lemma makes uniform. Then the hidden branch
looks uniform again, and the public key is the honest one. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst
namespace NoAdvice.Encapsulation
open Pke hiding plant
open Fast Pke.Path Pke.Path.Parts Unif
reuse Pke.Path in ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain : Generators.Computed.pay
reuse Pke.Path.Parts in ThreeXors.PublicKeys.KeyEncapsulation.HiddenBranch : seedAt plant close_seedAt head_value_plant
reuse Pke.Path.Parts in ThreeXors.PublicKeys.KeyEncapsulation.SecurityOfChain : law_drop

/-! ## Planted branches at one parameter -/
section One
variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] (S : Parts n ρ s Ks R₀ E₀ R₁ E₁) (w : Payload n ρ s Ks)

/-- The hidden branch, with the key and the matrix `q.2`, that is taken at the input `q.1` and there unmasks w. -/
def planted (q : V (ρ + 1) × V n × Hash n ρ s) : Branch n ρ s Ks := plant S w q.2 (seedAt S q.2 (flat (start s q.1)))

/-- The simulation of the first program, from the sender's input, the matrix and the simulator's coins. Of the rest of
the hidden branch it needs only y: the keys beside the sender's path, and the masked string. -/
def simulatedFrom (ξ : V (ρ + 1) × Hash n ρ s × R₀) (y : (Fin ((ρ + 1) * s) → V n) × Path.Hidden n ρ s Ks) : E₀ :=
  let z := flat (start s ξ.1)
  S.headBox.sim z (fun l => ((Path.leave z l).foldl shiftIn 0, S.tree.leaving (w.1 0) z l, y.1 l, ξ.2.1, y.2))
    (S.pay w (start s ξ.1)) ξ.2.2

variable [Finite Ks] [Finite R₀] [Nonempty R₀]

/-- The reduction draws the sender's input, the matrix and the simulator's coins first. -/
theorem law_simulatedHead :
    (law fun q : V (ρ + 1) × Branch n ρ s Ks × R₀ => simulatedHead S w q.1 q.2.1 q.2.2) = (unif _).bind fun ξ =>
      law fun q : V n × Path.Hidden n ρ s Ks => simulatedFrom S w ξ (S.seeds.leaving q.1 (flat (start s ξ.1)), q.2) :=
  let regroup : (V (ρ + 1) × Hash n ρ s × R₀) × V n × Path.Hidden n ρ s Ks ≃ V (ρ + 1) × Branch n ρ s Ks × R₀ :=
    ⟨fun ((x, H, r), k, v) => (x, (k, H, v), r), fun (x, (k, H, v), r) => ((x, H, r), k, v), fun _ => rfl, fun _ => rfl⟩
  (law_equiv regroup _).symm.trans (law_prod _)

omit [Finite Ks] in
/-- The same with a planted branch. -/
theorem law_simulatedHead_planted :
    (law fun q : (_ × _) × R₀ => simulatedHead S w q.1.1 (planted S w q.1) q.2) = (unif _).bind fun ξ =>
      law fun k => let z := flat (start s ξ.1)
        simulatedFrom S w ξ (S.seeds.leaving k z, (0, w) + S.long (S.seeds.value k z + linearHash ξ.2.1 z)) :=
  let regroup : (V (ρ + 1) × Hash n ρ s × R₀) × V n ≃ (V (ρ + 1) × V n × Hash n ρ s) × R₀ :=
    ⟨fun ((x, H, r), k) => ((x, k, H), r), fun ((x, k, H), r) => ((x, H, r), k), fun _ => rfl, fun _ => rfl⟩
  (law_equiv regroup _).symm.trans (law_prod _)

variable [Finite R₁] [Nonempty R₁]

/-- The honest public key, with a uniform capsule and a uniform session key. -/
def idealView : Law (View n ρ s Ks E₀ E₁) :=
  law fun p : ((KeyChain n ρ × Rest n ρ s Ks R₀ R₁) × Blocks (ρ + 1) s) × Ks => S.challenge p.1.1.1 p.1.1.2 p.1.2 p.2

end One

/-- A path, a string that is to be masked, and a shift of the seed. -/
abbrev Masking (n ρ s : ℕ) (Ks : Type) : Type := V ((ρ + 1) * s) × Path.Hidden n ρ s Ks × V n

/-- All the coins of the last hybrids. -/
abbrev AllCoins (n ρ s : ℕ) (Ks R₀ R₁ : Type) : Type := (Advice n ρ s Ks R₀ R₁ × KeyChain n ρ) × Tag ρ s Ks

/-! ## The reduction -/

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks R₀ E₀ R₁ E₁ : α → Type}
  [∀ a, Bits (Ks a)] [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))]
  [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)] [∀ a, Finite (Ks a)]
  [∀ a, Coded (R₀ a)] [∀ a, Finite (R₀ a)] [∀ a, Nonempty (R₀ a)] [∀ a, Coded (E₀ a)]
  [∀ a, Coded (R₁ a)] [∀ a, Finite (R₁ a)] [∀ a, Nonempty (R₁ a)] [∀ a, Coded (E₁ a)]
  {S : ∀ a, Parts (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a)}

namespace SecureParts
variable (h : SecureParts e S)
include h

/-- A string that is masked under a uniform seed looks uniform. -/
theorem pad : LooksUniform (ext e fun a => Path.Hidden (n a) (ρ a) (s a) (Ks a)) fun p k => p.2 + (S p.1).long k := by
  lengths_of h
  exact Generator.image (G := fun p => (S p.1).long) h.long.weaken (fun p v => p.2 + v) fun p => law_add_left p.2

/-- Given the keys beside a path, a string that is masked under a shift of the key at its end looks uniform. -/
theorem masked : Secure (ext e fun a => Masking (n a) (ρ a) (s a) (Ks a))
    (fun p => law fun q : V (n p.1) × Path.Hidden (n p.1) (ρ p.1) (s p.1) (Ks p.1) =>
      ((S p.1).seeds.leaving q.1 p.2.1, q.2))
    fun p => law fun k =>
      ((S p.1).seeds.leaving k p.2.1, p.2.2.1 + (S p.1).long ((S p.1).seeds.value k p.2.1 + p.2.2.2)) := by
  lengths_of h
  have := h.computed.long
  have := h.computed.seeds.leaving (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
  have punctured := Generator.leaving (e := ext e fun a => Masking (n a) (ρ a) (s a) (Ks a))
    (P := fun p => (S p.1).seeds) (z := fun p => p.2.1) h.double.weaken (.refl _)
    (h.computed.toComputed.pull _ ptree_ext).seeds (by ptime) (by ptime) (by ptime) (by ptime)
  -- The left side looks uniform.
  have siblings := Generator.image punctured (fun _ y => y.1) fun _ => law_fst fun L => L
  have left := Generator.beside (e := ext e fun a => Masking (n a) (ρ a) (s a) (Ks a))
    (H := fun p (v : Path.Hidden (n p.1) (ρ p.1) (s p.1) (Ks p.1)) => v) siblings (.refl _)
  -- So does the right side, since the leaf serves as a fresh seed.
  have mask := Secure.pull (e' := ext e fun a => Masking (n a) (ρ a) (s a) (Ks a)) h.pad fun p => ⟨p.1, p.2.2.1⟩
  have shifted := Generator.rekey mask (fun p (k : V (n p.1)) => k + p.2.2.2) fun p => law_add_right p.2.2.2
  have both := Generator.beside (e := ext e fun a => Masking (n a) (ρ a) (s a) (Ks a))
    (G := fun p (L : Fin ((ρ p.1 + 1) * s p.1) → V (n p.1)) => L) (.refl _) shifted
  have right := Generator.derive punctured _ both
  exact Secure.trans left (Secure.symm right)

/-- So in the simulation, the payload may be planted at the sender's input. -/
theorem plant_payload : Secure (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a))
    (fun p => law fun q : _ × _ × R₀ p.1 => simulatedHead (S p.1) p.2 q.1 q.2.1 q.2.2)
    fun p => law fun q : (_ × _) × R₀ p.1 => simulatedHead (S p.1) p.2 q.1.1 (planted (S p.1) p.2 q.1) q.2 := by
  lengths_of h
  have : PTime (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a) × (V (ρ a + 1) × Hash (n a) (ρ a) (s a) × R₀ a) ×
        (Fin ((ρ a + 1) * s a) → V (n a)) × Path.Hidden (n a) (ρ a) (s a) (Ks a))
      fun p => simulatedFrom (S p.1) p.2.1 p.2.2.1 p.2.2.2 := by
    have := h.ptime_leaving
    have := h.computed.headBox.sim
    have := Generators.Computed.pay h.computed.toComputed
    unfold simulatedFrom
    ptime
  exact h.masked.reduction (fun p => V (ρ p.1 + 1) × Hash (n p.1) (ρ p.1) (s p.1) × R₀ p.1)
    (fun p ξ => ⟨p.1, flat (start _ ξ.1), (0, p.2), linearHash ξ.2.1 (flat (start _ ξ.1))⟩)
    (fun p => simulatedFrom (S p.1) p.2) (fun p => law_simulatedHead (S p.1) p.2)
    fun p => law_simulatedHead_planted (S p.1) p.2

theorem ptime_planted :
    PTime (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a) × V (ρ a + 1) × V (n a) × Hash (n a) (ρ a) (s a))
      fun p => planted (S p.1) p.2.1 p.2.2 := by
  lengths_of h
  have := h.computed.long
  have := h.computed.seeds.value (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
  unfold planted plant seedAt
  ptime

/-- A branch that is planted at a uniform input looks uniform, because the seed at that input is nearly uniform. -/
theorem planted_looksUniform :
    LooksUniform (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a)) fun p => planted (S p.1) p.2 := by
  lengths_of h
  refine Secure.trans (ν := fun p => law fun y : _ × V (n p.1) => plant (S p.1) p.2 y.1 y.2)
    (.of_close (fun ⟨a, w⟩ => ?_) h.seed.weaken) ?_
  · have long : (2 : ℝ) ^ n a ≤ 4 * (1 / 2 ^ n a) ^ 2 * 2 ^ (ρ a + 1) :=
      calc _ = 1 * (1 / 2 ^ n a) ^ 2 * (2 : ℝ) ^ (n a * 3) := by rw [pow_mul]; field_simp
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (pow_le_pow_right₀ one_le_two (by have := h.lengths a; omega)) (by positivity) (by positivity)
    rw [← law_equiv (Equiv.prodComm ..) (planted (S a) w)]
    exact (close_seedAt (S := S a) (Nat.zero_lt_of_lt (h.lengths a).2) (by positivity) long).map
      fun y => plant (S a) w y.1 y.2
  · have mask := Secure.pull (e' := ext e fun a => Payload (n a) (ρ a) (s a) (Ks a)) h.pad fun p => ⟨p.1, 0, p.2⟩
    have all := Generator.beside (e := ext e fun a => Payload (n a) (ρ a) (s a) (Ks a))
      (G := fun p (ζ : V (n p.1) × Hash (n p.1) (ρ p.1) (s p.1)) => ζ) (.refl _) mask
    exact Generator.image all (fun _ y => (y.1.1, y.1.2, y.2)) fun _ => law_bijective (Equiv.prodAssoc ..).bijective

/-- The simulation of the first program at a uniform input, with the tag that the payload prescribes, looks like the
honest encoding. -/
theorem hidden_branch : Secure (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a))
    (fun p => law fun q : _ × _ × R₀ p.1 => simulatedHead (S p.1) p.2 q.1 q.2.1 q.2.2)
    fun p => law fun q : _ × R₀ p.1 => (S p.1).headBox.enc (0, p.2.1 0, q.1) q.2 := by
  lengths_of h
  have := h.ptime_planted
  have := h.computed.headBox.enc
  have forget := Secure.random_map h.planted_looksUniform fun p ω => (S p.1).headBox.enc (0, p.2.1 0, ω)
  refine h.plant_payload.trans (Secure.trans ?_ (forget.congr (fun _ => rfl) fun _ => law_prod _))
  -- With the payload planted, the program does output the adjusted tag. So it may be encoded honestly.
  refine Secure.reduction (Secure.symm h.head) (fun p => V (ρ p.1 + 1) × V (n p.1) × Hash (n p.1) (ρ p.1) (s p.1))
    (fun p q => ⟨p.1, (0, p.2.1 0, planted (S p.1) p.2 q), flat (start _ q.1)⟩) (fun _ _ E => E)
    (fun ⟨a, w⟩ => ?_) fun _ => rfl
  simp only [planted, head_value_plant, (S a).head_leaving]
  exact law_prod fun q : (_ × _) × R₀ a => simulatedHead (S a) w q.1.1 (planted (S a) w q.1) q.2

/-- **The programs may be encoded honestly again,** while the capsule and the session key stay uniform. -/
theorem simulated_ideal : Secure e (fun a => simulatedView (S a)) fun a => idealView (S a) := by
  lengths_of h
  have := h.ptime_withHead
  refine Secure.trans (ν := fun a => law fun p : AllCoins (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) =>
    (S a).honest p.1.1.1 p.1.1.2.1 p.1.2 p.1.1.2.2 p.2) ?_ ?_
  · -- The later programs: everything but their coins is drawn.
    have part (a) : IsPart (fun p : AllCoins (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) => p.1.1.2.1.2.2)
      fun p r => (((p.1.1.1, (p.1.1.2.1.1, p.1.1.2.1.2.1, r), p.1.1.2.2), p.1.2), p.2) := {}
    exact h.links.symm.reduction (fun a => AllCoins (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a))
      (fun a p => ⟨a, p.1.1.1, p.1.1.2.1.1, p.1.1.2.1.2.1, p.1.2, p.1.1.2.2, p.2⟩) (fun _ _ v => v)
      (fun a => (part a).law_eq _) fun a => (part a).law_eq _
  · -- The first program: everything but its coins, its hidden branch and the sender's input is drawn.
    have part (a) : IsPart
      (fun p : AllCoins (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) => (p.1.1.1, p.1.1.2.1.1, p.1.1.2.1.2.1))
      fun p q => (((q.1, (q.2.1, q.2.2, p.1.1.2.1.2.2), p.1.1.2.2), p.1.2), p.2) := {}
    exact h.hidden_branch.reduction (fun a => AllCoins (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a))
      (fun a p => ⟨a, p.1.2, p.1.1.2.2, p.2⟩) (fun a p => withHead (S a) (p.1.2, p.1.1.2.2, p.2) p.1.1.2.1.2.2)
      (fun a => (part a).law_eq _) fun a => (law_comp law_drop _).symm.trans (((part a).law_eq _).trans
        (Law.bind_congr _ fun p => law_snd (Ξ := V (ρ a + 1)) fun q : _ × R₀ a =>
          (S a).challenge p.1.2 (q.1, q.2, p.1.1.2.1.2.2) p.1.1.2.2 p.2.2))

/-- **Proposition 20.5(a).** To algorithms, the capsule and the session key look uniform, given the public key and the
last secret key punctured at the capsule. -/
theorem real_ideal : Secure e (fun a => realView (S a)) fun a => idealView (S a) :=
  (h.real_hybrid.trans h.hybrid_simulated).trans h.simulated_ideal

end SecureParts
end NoAdvice.Encapsulation
