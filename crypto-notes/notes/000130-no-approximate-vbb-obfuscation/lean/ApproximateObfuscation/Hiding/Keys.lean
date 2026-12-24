import ApproximateObfuscation.Background.Runs
import ApproximateObfuscation.Construction.Efficiency
import ApproximateObfuscation.Hiding.Hit
import ApproximateObfuscation.Pseudorandom
import Shared.Cryptography.OneWay.Flatten

/-!
# Pseudorandom secrets from a short key

The key consists of the matrix `M` and the key of one pseudorandom function. That function supplies `H` and the round functions of
five Feistel networks. (The paper gives each of them a key of its own.) By the theorem of Luby and Rackoff, the resulting secrets
look like truly random ones.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Hiding

open Complexity Cryptography Shared Function

variable {n : ℕ}

/-! ## Oracle access to the secrets -/

/-- One query evaluates the five permutations, forward or backward, evaluates `H`, and reads `M`. -/
def access (s : Secrets n) (q : Bool × Str n) : (Fin 5 → Str n) × F2 × HashMatrix n :=
  (fun i => bothWays (![s.π₁, s.π₂, s.π₃, s.π₄, s.π₅] i) q, s.H q.2, s.M)

/-- Secrets drawn from `μ` give an event `E` nearly the same probability as truly random secrets do. The event may depend on an
attacker's coins `z`. It must be decidable with polynomially many queries to the secrets, and in polynomial time whenever the
secrets are efficient. -/
def LooksRandom (𝒜 : Attackers) {m : ℕ → ℕ} (μ : ∀ n, Law (Secrets (m n))) : Prop :=
  ∀ e, 𝒜.Knows e → ∀ {Z : ℕ → Type} [∀ n, Coded (Z n)] {ζ : ∀ n, Law (Z n)}, PSample e ζ →
    ∀ (E : ∀ n, Z n → Secrets (m n) → Prop) {q : ℕ → ℕ}, PBound e q → (∀ n z, Determined access (E n z) (q n)) →
      (∀ {α : Type} {e' : α → Tree} (n : α → ℕ) (z : ∀ a, Z (n a)) (s : ∀ a, Secrets (m (n a))),
        (PTree e' fun a => e (n a)) → PTime e' z → Secrets.Computed e' s → PDec e' fun a => E (n a) (z a) (s a)) →
      Negligible fun n => (ζ n).ex fun z => (μ n).pr (E n z) - (unif (Secrets (m n))).pr (E n z)

/-! ## Feistel networks -/

/-- Four Feistel rounds, on strings of length `2 n`. -/
def cipher (f : Fin 4 → Str n → Str n) : Equiv.Perm (Str (n + n)) := (Fin.appendEquiv n n).permCongr (feistel f)

theorem bothWays_permCongr {X Y : Type} (φ : X ≃ Y) (π : Equiv.Perm X) :
    bothWays (φ.permCongr π) = fun q => φ (bothWays π (q.1, φ.symm q.2)) := by
  funext ⟨b, y⟩
  cases b <;> rfl

/-- The theorem of Luby and Rackoff, from the library. -/
theorem queryIndist_cipher (q : ℕ) :
    QueryIndist q (2 * q ^ 2 / 2 ^ n) (law fun f => bothWays (cipher f)) (idealPermutation (Str (n + n))) := by
  have halves := (queryIndist_feistel_four (G := Str n) (q * 1)).map
    (C := fun O (x : Bool × Str (n + n)) => Fin.appendEquiv n n (O (x.1, (Fin.appendEquiv n n).symm x.2)))
    fun _ => (HasQueries.query _).map _
  rw [idealPermutation, ← law_equiv (Fin.appendEquiv n n).permCongr]
  simp only [cipher, bothWays_permCongr]
  exact halves.mono le_rfl (by simp)

theorem hasQueries_feistel {Q R : Type} {r : ℕ} {f : (Q → R) → Fin r → Str n → Str n} (h : ∀ j y, HasQueries (f · j y) 1) :
    ∀ q, HasQueries (fun O => bothWays (feistel (f O)) q) r := by
  induction r with
  | zero => rintro ⟨_ | _, x⟩ <;> exact .const x
  | succ r ih =>
    have later := ih (f := fun O j => f O j.succ) fun j => h j.succ
    rintro ⟨_ | _, x⟩
    · exact (later (false, x)).bind fun y => (h 0 y.1).map fun z => (y.2 - z, y.1)
    · exact ((h 0 x.2).bind fun z => later (true, x.2, x.1 + z)).mono (Nat.add_comm ..).le

theorem ptime_feistel {α : Type} {e : α → Tree} {n : α → ℕ} {r : ℕ} {f : ∀ a, Fin r → Str (n a) → Str (n a)} (hn : PTime e n)
    (h : ∀ j, PTime (ext e fun a => Str (n a)) fun p => f p.1 j p.2) :
    (PTime (ext e fun a => Str (n a) × Str (n a)) fun p => feistel (f p.1) p.2) ∧
      PTime (ext e fun a => Str (n a) × Str (n a)) fun p => (feistel (f p.1)).symm p.2 := by
  induction r with
  | zero => exact ⟨.var, .var⟩
  | succ r ih =>
    obtain ⟨forward, backward⟩ := ih (f := fun a j => f a j.succ) fun j => h j.succ
    have round {g : ∀ a, Str (n a) → Str (n a)} (hg : PTime (ext e fun a => Str (n a)) fun p => g p.1 p.2) :
        (PTime (ext e fun a => Str (n a) × Str (n a)) fun p => feistelRound (g p.1) p.2) ∧
          PTime (ext e fun a => Str (n a) × Str (n a)) fun p => (feistelRound (g p.1)).symm p.2 := by
      simp only [feistelRound_apply, feistelRound_symm_apply]
      constructor <;> ptime [PTime.sub']
    obtain ⟨go, undo⟩ := round (g := (f · 0)) (h 0)
    exact ⟨forward.pull (fun p : Σ a, Str (n a) × Str (n a) => ⟨p.1, feistelRound (f p.1 0) p.2⟩) (ptree_ext.node go),
      undo.pull (fun p : Σ a, Str (n a) × Str (n a) => ⟨p.1, (feistel (f p.1 ·.succ)).symm p.2⟩) (ptree_ext.node backward)⟩

theorem ptime_cipher {α : Type} {e : α → Tree} {n : α → ℕ} {f : ∀ a, Fin 4 → Str (n a) → Str (n a)} (hn : PTime e n)
    (h : ∀ j, PTime (ext e fun a => Str (n a)) fun p => f p.1 j p.2) :
    (PTime (ext e fun a => Str (n a + n a)) fun p => cipher (f p.1) p.2) ∧
      PTime (ext e fun a => Str (n a + n a)) fun p => (cipher (f p.1)).symm p.2 := by
  have joined {g : ∀ a, Str (n a) × Str (n a) → Str (n a) × Str (n a)}
      (hg : PTime (ext e fun a => Str (n a) × Str (n a)) fun p => g p.1 p.2) :
      PTime (ext e fun a => Str (n a + n a)) fun p => Fin.appendEquiv _ _ (g p.1 ((Fin.appendEquiv _ _).symm p.2)) := by
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    ptime
  exact ⟨joined (g := fun a => feistel (f a)) (ptime_feistel hn h).1,
    joined (g := fun a => (feistel (f a)).symm) (ptime_feistel hn h).2⟩

/-! ## The secrets that one function supplies -/

/-- A function that gives a value of `H` on long strings, and the values of all the round functions on short ones. -/
abbrev Source (n : ℕ) : Type := Str (n + n) ⊕ Str n → F2 × (Fin 5 → Fin 4 → Str n)

/-- The secrets with the given parts. -/
def assemble (M : HashMatrix n) (H : Str n → F2) (π : Fin 5 → Equiv.Perm (Str n)) : Secrets n := ⟨H, π 0, π 1, π 2, π 3, π 4, M⟩

/-- The secrets that are made from a matrix and a source. -/
def ofSource (M : HashMatrix (n + n)) (T : Source n) : Secrets (n + n) :=
  assemble M (fun r => (T (.inl r)).1) fun i => cipher fun j y => (T (.inr y)).2 i j

theorem access_assemble (M : HashMatrix n) (H : Str n → F2) (π : Fin 5 → Equiv.Perm (Str n)) :
    access (assemble M H π) = fun q => (fun i => bothWays (π i) q, H q.2, M) :=
  funext fun _ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

theorem assemble_bijective :
    Bijective fun p : (HashMatrix n × (Str n → F2)) × (Fin 5 → Equiv.Perm (Str n)) => assemble p.1.1 p.1.2 p.2 :=
  bijective_iff_has_inverse.2 ⟨fun s => ((s.M, s.H), ![s.π₁, s.π₂, s.π₃, s.π₄, s.π₅]),
    fun _ => Prod.ext rfl (funext fun i => by fin_cases i <;> rfl), fun _ => rfl⟩

theorem hasQueries_ofSource (M : HashMatrix (n + n)) (q : Bool × Str (n + n)) :
    HasQueries (fun T => access (ofSource M T) q) 21 := by
  simp only [ofSource, access_assemble, cipher, bothWays_permCongr]
  exact (HasQueries.pi fun i => (hasQueries_feistel (f := fun (T : Source n) j y => (T (.inr y)).2 i j)
    (fun j y => (HasQueries.query _).map fun a : F2 × (Fin 5 → Fin 4 → Str n) => a.2 i j) _).map _).pair
      ((HasQueries.query _).map fun a : F2 × (Fin 5 → Fin 4 → Str n) => (a.1, M))

theorem computed_ofSource {α : Type} {e : α → Tree} {n : α → ℕ} {M : ∀ a, HashMatrix (n a + n a)} {T : ∀ a, Source (n a)}
    (hn : PTime e n) (hM : PTime e M) (hT : PTime (ext e fun a => Str (n a + n a) ⊕ Str (n a)) fun p => T p.1 p.2) :
    Secrets.Computed e fun a => ofSource (M a) (T a) :=
  have π (i : Fin 5) := ptime_cipher (f := fun a j y => (T a (.inr y)).2 i j) hn fun _ => by ptime
  have H : PTime (ext e fun a => Str (n a + n a)) fun p => (T p.1 (.inl p.2)).1 := by ptime
  ⟨by ptime, H, (π 0).1, (π 1).1, (π 2).1, (π 3).1, (π 4).1, (π 0).2, (π 1).2, hM⟩

/-- With a truly random source, few queries cannot tell the secrets from truly random ones. -/
theorem queryIndist_ofSource (q : ℕ) : QueryIndist q ((10 * q ^ 2 : ℕ) / 2 ^ n)
    (law fun p : HashMatrix (n + n) × Source n => access (ofSource p.1 p.2)) (law access) := by
  have split : (law fun T : Source n => (fun r => (T (.inl r)).1, fun i j y => (T (.inr y)).2 i j)) = unif _ :=
    law_of_surjective (.mk' _ fun _ _ => rfl) fun p => ⟨Sum.elim (fun r => (p.1 r, 0)) fun y => (0, fun i j => p.2 i j y), rfl⟩
  have close := QueryIndist.bind (unif (HashMatrix (n + n))) fun M => .bind (unif (Str (n + n) → F2)) fun H =>
    (queryIndist_copies (queryIndist_cipher (n := n) (q * 1)) 5).map (C := fun O x => (O x, H x.2, M))
      fun x => (HasQueries.query x).map (·, H x.2, M)
  simp only [idealPermutation, Law.iid, ← law_pi_eq_pi, law_map] at close
  convert close.mono le_rfl (le_of_eq (b := ((10 * q ^ 2 : ℕ) / 2 ^ n : ℝ)) (by push_cast; ring)) using 1
  · refine (law_prod _).trans (Law.bind_congr _ fun M => ?_)
    exact (law_comp split fun p => access (assemble M p.1 fun i => cipher (p.2 i))).trans
      (by simp only [law_prod, access_assemble])
  · rw [← law_comp (law_bijective assemble_bijective), law_prod, unif_prod]
    simp only [access_assemble]
    rfl

/-! ## Keys -/

/-- **One-way functions give short keys for secrets that look random.** -/
theorem exists_keys {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) : ∃ (a : ℕ → ℕ) (s : ∀ n, Str (a n) → Secrets (n + n)),
    PTime enc a ∧ (Secrets.Computed (ext enc fun n => Str (a n)) fun p => s p.1 p.2) ∧ LooksRandom 𝒜 fun n => law (s n) := by
  obtain ⟨b, F, hb, hF, secure⟩ := h.prf (fun n => Str (n + n) ⊕ Str n) (fun n => F2 × (Fin 5 → Fin 4 → Str n))
    (by ptime) (by ptime)
  have matrices : PSpace enc fun n => HashMatrix (n + n) := by ptime
  obtain ⟨a, φ, -, ha, -, parse, -⟩ := exists_flattening (fun n => HashMatrix (n + n) × Str (b n)) (matrices.prod (.cube hb))
  have parts := efficient_iff.1 parse
  refine ⟨a, fun n r => ofSource ((φ n).symm r).1 (F n ((φ n).symm r).2), ha,
    computed_ofSource PTime.self.weaken parts.fst (hF.call₂ PTime.self.weaken.weaken parts.snd.weaken .var), ?_⟩
  intro e he Z _ ζ hζ E q hq few fast
  have hn := he.parameter
  choose g hg decides using few
  -- First the pseudorandom function is replaced by a random one.
  have source := secure.event he (hζ.prod (PSample.unif (matrices.pull id hn)))
    (fun n (z : Z n × HashMatrix (n + n)) T => E n z.1 (ofSource z.2 T)) (hq.mul (.const 21))
    (fun n z => ((hg n z.1).comp (hasQueries_ofSource z.2)).congr fun _ => decides ..)
    fun K _ G hG => fast (fun p : Σ p : Σ n, K n, Z p.1 × HashMatrix (p.1 + p.1) => p.1.1) _ _ PTree.self.fst.fst PTime.var.fst
      (computed_ofSource hn.weaken.weaken PTime.var.snd (hG.call₂ hn.weaken.weaken.weaken PTime.var.weaken.weaken .var))
  -- Then the Feistel networks are replaced by random permutations.
  have networks : Negligible fun n => (ζ n).ex fun z =>
      ((unif (HashMatrix (n + n) × Source n)).pr fun p => E n z (ofSource p.1 p.2)) - (unif _).pr (E n z) :=
    (negligible_div_two_pow (he.polyBounded ((PBound.const 10).mul (hq.pow 2)))).of_le (.of_forall fun n =>
      Law.abs_ex_le_const _ fun z => by
        simpa only [Law.pr_map, pr_law, id, decides] using (queryIndist_ofSource (q n)).close (hg n z) id)
  refine (source.add networks).congr fun n => ?_
  rw [Law.ex_prod, ← Law.ex_add]
  refine Law.ex_congr _ fun z => ?_
  rw [pr_law, pr_unif_equiv (φ n).symm fun p => E n z (ofSource p.1 (F n p.2)), pr_unif_prod, pr_unif_prod, Law.ex_sub]
  exact sub_add_sub_cancel ..

end ApproximateObfuscation.Hiding
