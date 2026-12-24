import ThreeXors.PuncturedKeys.Simulations
import ThreeXors.PuncturedKeys.AnyNotion.Notions

/-! # Punctured keys survive packaging

If a scheme is padded, then so are its views. If a random string is published, then it is added to the public key of
each view. So having punctured keys is a `Notion`, and so is ordinary security against chosen ciphertexts. -/

open scoped Classical

noncomputable section
namespace Pke.Cca

variable {D Ω PK PK' R C C' P : Type} {s s' t w B : ℕ} {ε ε' η : ℝ}

/-! ## Changing the views of a simulation -/

/-- Applies f to the public keys and g to the ciphertexts, and decrypts with `dec`. -/
def Simulation.map (σ : Simulation PK C) (f : PK → PK') (g : C → C') (dec : V σ.keyLen × C' → F2 × F2) :
    Simulation PK' C' :=
  ⟨σ.coins, σ.keyLen, fun ω => View.map (fun k => (f k.1, k.2)) g (σ.real ω),
    fun ω => View.map (fun k => (f k.1, k.2)) g (σ.ideal ω), dec⟩

section Map
variable [Bits PK] [Bits PK'] [Bits C] [Bits C'] {σ : Simulation PK C} {f : PK → PK'} {g : C → C'}
  {dec : V σ.keyLen × C' → F2 × F2}

/-- Changing a view by projections is a projection. -/
private theorem isProj_change {k : ℕ} (hf : IsProj f) (hg : IsProj g) :
    IsProj (View.map (fun x : PK × V k => (f x.1, x.2)) g) :=
  isProj_viewMap ((hf.comp IsProj.id.fst).prodMk IsProj.id.snd) hg

/-- Projections add no gates, so only the new decryption makes the simulation larger. -/
theorem Simulation.HasSize.map (h : σ.HasSize w) (hf : IsProj f) (hg : IsProj g) (hdec : HasGates dec (w + t)) :
    (σ.map f g dec).HasSize (w + t) :=
  ⟨h.lengths.trans_le (w.le_add_right t), (h.real.rewire .id (isProj_change hf hg)).mono (w.le_add_right t),
    (h.ideal.rewire .id (isProj_change hf hg)).mono (w.le_add_right t), hdec⟩

/-- Attackers are measured in multiples of the size of the simulation, so t more gates cost at most a factor t + 1. -/
theorem Simulation.HasSize.room (h : σ.HasSize w) (le : s' * (t + 1) ≤ s) : s' * (w + t) ≤ s * w := by
  have : t ≤ t * w := Nat.le_mul_of_pos_right t (Nat.zero_lt_of_lt h.lengths)
  refine le_trans ?_ (Nat.mul_le_mul_right w le)
  rw [Nat.mul_assoc, Nat.succ_mul]
  exact Nat.mul_le_mul_left s' (by omega)

/-- A simulation stays good under projections of its views that lose nothing of the ciphertexts, if the new decryption
needs only t more gates. -/
theorem Simulation.Good.map (h : σ.Good s ε) (hf : IsProj f) (hg : IsProj g) {back : C' → C}
    (inverse : ∀ c, back (g c) = c) (hdec : ∀ w, HasGates σ.dec w → HasGates dec (w + t)) (le : s' * (t + 1) ≤ s) :
    (σ.map f g dec).Good s' ε := by
  obtain ⟨⟨w, size, hidden⟩, ideal⟩ := h
  exact ⟨⟨w + t, size.map hf hg (hdec w size.dec), (hidden.map_proj (isProj_change hf hg)).mono (size.room le) le_rfl⟩,
    ideal.map (fun k => (f k.1, k.2)) inverse⟩

theorem Simulation.Good.mono (h : σ.Good s ε) (le : ε ≤ ε') : σ.Good s ε' := by
  obtain ⟨⟨w, size, hidden⟩, ideal⟩ := h
  exact ⟨⟨w, size, hidden.mono le_rfl le⟩, ideal.mono le⟩

end Map

/-! ## Padding -/

section Pad
variable {padK : PK → V B} {cutK : V B → PK} (padC : C → V B) (cutC : V B → C)

/-- Decryption that rejects every string that is not a padded ciphertext. -/
def padDecryption (dec : C → F2 × F2) (q : V B) : F2 × F2 := if padC (cutC q) = q then dec (cutC q) else 0

/-- The challenger of the padded scheme. -/
def Challenger.pad (padK : PK → V B) (x : Challenger PK C) : Challenger (V B) (V B) :=
  (padK x.1, fun m => padC (x.2.1 m), padDecryption padC cutC x.2.2)

/-- The simulation of the padded scheme. -/
def Simulation.pad (padK : PK → V B) (σ : Simulation PK C) : Simulation (V B) (V B) :=
  σ.map padK padC fun p => padDecryption padC cutC (fun c => σ.dec (p.1, c)) p.2

variable {padC cutC}

/-- Checking the padding takes 2B + 2 gates. -/
theorem hasGates_padDecryption [Bits P] [Bits C] {dec : P × C → F2 × F2} (h : HasGates dec w) (hpad : IsProj padC)
    (hcut : IsProj cutC) :
    HasGates (fun p : P × V B => padDecryption padC cutC (fun c => dec (p.1, c)) p.2) (w + (2 * B + 2)) := by
  have cut : IsProj fun p : P × V B => cutC p.2 := hcut.comp IsProj.id.snd
  have valid := ((hpad.comp cut).hasCirc (s := 0)).eqTest (IsProj.id.snd.hasCirc (s := 0))
  have both := valid.smul (h.hasCirc.comp_proj (IsProj.id.fst.prodMk cut))
  refine ((both.congr fun p => ?_).mono (by simp; omega)).hasGates
  unfold padDecryption
  split_ifs <;> simp

variable [DecidableEq C]

/-- Playing from a padded view is the same as padding the challenger. -/
theorem Simulation.challengers_pad (σ : Simulation PK C) (inverse : ∀ c, cutC (padC c) = c) :
    (σ.pad padC cutC padK).challengers = σ.challengers.map (Challenger.pad padC cutC padK) := by
  refine law_congr (Ω := V σ.coins) fun ω => Prod.ext rfl (Prod.ext rfl (funext fun q => ?_))
  change (if q = padC _ then _ else if q = padC _ then _ else if padC (cutC q) = q then _ else 0) =
    if padC (cutC q) = q then (if cutC q = _ then _ else if cutC q = _ then _ else _) else 0
  by_cases valid : padC (cutC q) = q
  · have same (c : C) : q = padC c ↔ cutC q = c := ⟨fun h => h ▸ inverse c, fun h => h ▸ valid.symm⟩
    rw [ite_eq_left valid, ite_eq_left valid]
    exact if_congr (same _) rfl (if_congr (same _) rfl rfl)
  · have other (c : C) : q ≠ padC c := fun h => valid (by rw [h, inverse])
    rw [ite_eq_right (other _), ite_eq_right (other _), ite_eq_right valid, ite_eq_right valid]

variable [Finite Ω] [Nonempty Ω] [Finite R] [Nonempty R] {E : System Ω PK R F2 C} {cutΩ : V B → Ω} {cutR : V B → R}

/-- After padding, the simulated challengers are as close to the true one as before. -/
theorem close_pad {σ : Ω → Simulation PK C} (hΩ : law cutΩ = unif Ω) (hK : ∀ pk, cutK (padK pk) = pk)
    (hR : law cutR = unif R) (hC : ∀ c, cutC (padC c) = c)
    (close : Close ε (law E.challenger) ((unif Ω).bind fun ω => (σ ω).challengers)) :
    Close ε (law (E.pad cutΩ padK cutK cutR padC cutC).challenger)
      ((unif (V B)).bind fun ω => ((σ (cutΩ ω)).pad padC cutC padK).challengers) := by
  have real : law (E.pad cutΩ padK cutK cutR padC cutC).challenger =
      (law E.challenger).map (Challenger.pad padC cutC padK) := by
    rw [← law_comp (law_pair_unif hΩ fun _ => hR) E.challenger]
    exact law_congr fun x => Prod.ext rfl
      (Prod.ext (funext fun m => congrArg (fun pk => padC (E.enc pk m _)) (hK _)) rfl)
  rw [← hΩ] at close
  simp only [real, Simulation.challengers_pad _ hC]
  exact close.map _

/-- Lemma 29.2(a) for punctured keys: padding to B bits costs a factor 2B + 3. -/
theorem System.Punctured.pad [Bits PK] [Finite PK] [Nonempty PK] [Bits C] [Finite C] [Nonempty C]
    (hΩ : law cutΩ = unif Ω) (hK : Padding PK B padK cutK) (hR : law cutR = unif R) (hC : Padding C B padC cutC)
    (h : E.Punctured s ε) (le : s' * (2 * B + 3) ≤ s) : (E.pad cutΩ padK cutK cutR padC cutC).Punctured s' ε := by
  obtain ⟨σ, rare, close⟩ := h
  refine ⟨fun ω => (σ (cutΩ ω)).pad padC cutC padK, ?_, close_pad hΩ hK.cut_pad hR hC.cut_pad close⟩
  rw [← hΩ, pr_law] at rare
  exact (Law.pr_mono _ fun ω bad (good : (σ (cutΩ ω)).Good s ε) => bad (good.map hK.isProj_pad hC.isProj_pad hC.cut_pad
    (fun _ small => hasGates_padDecryption small hC.isProj_pad hC.isProj_cut) le)).trans rare

end Pad

/-! ## Publishing a random string -/

/-- Adds the string y to the public key of both views. -/
def Simulation.publish (y : D) (σ : Simulation PK C) : Simulation (D × PK) C :=
  σ.map (fun pk => (y, pk)) (fun c => c) σ.dec

variable [Finite D] [Nonempty D] [Finite Ω] [Nonempty Ω] [Finite R] [Nonempty R] [DecidableEq C]

/-- A probability that is at most ε for all but a fraction η of the strings is at most ε + η on average. -/
private theorem mean_le {bad : D → Prop} {φ : D → ℝ} (nonneg : 0 ≤ ε) (rare : (unif D).pr bad ≤ η) (one : ∀ y, φ y ≤ 1)
    (small : ∀ y, ¬bad y → φ y ≤ ε) : (unif D).ex φ ≤ ε + η :=
  ((unif D).ex_le_add_pr nonneg one small).trans (add_le_add le_rfl rare)

/-- After publishing, the distance between the simulated challengers and the true one grows by at most the fraction of
bad strings. -/
theorem close_draw {E : D → System Ω PK R F2 C} {σ : D → Ω → Simulation PK C} {bad : D → Prop} (nonneg : 0 ≤ ε)
    (rare : (unif D).pr bad ≤ η)
    (close : ∀ y, ¬bad y → Close ε (law (E y).challenger) ((unif Ω).bind fun ω => (σ y ω).challengers)) :
    Close (ε + η) (law (System.draw E).challenger)
      ((unif (D × Ω)).bind fun p => ((σ p.1 p.2).publish p.1).challengers) := by
  intro A
  -- Both probabilities are averages over the published string.
  have real : (law (System.draw E).challenger).pr A =
      (unif D).ex fun y => (law (E y).challenger).pr fun x => A ((y, x.1), x.2) := by
    rw [pr_law, ← law_bijective (Equiv.prodAssoc D Ω R).symm.bijective, pr_law, pr_unif_prod]
    rfl
  have simulated : ((unif (D × Ω)).bind fun p => ((σ p.1 p.2).publish p.1).challengers).pr A =
      (unif D).ex fun y => ((unif Ω).bind fun ω => (σ y ω).challengers).pr fun x => A ((y, x.1), x.2) := by
    rw [Law.pr_bind, ex_unif_pair]
    rfl
  rw [real, simulated]
  refine (Law.abs_ex_sub_le _ fun _ => le_rfl).trans (mean_le nonneg rare (fun _ => ?_) fun y good => close y good _)
  exact abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

omit [Finite Ω] [Finite R] [DecidableEq C] in
/-- Every scheme has some simulation, which need not be good. -/
theorem System.nonempty_simulation (E : System Ω PK R F2 C) : Nonempty (Simulation PK C) :=
  let x := E.challenger (Classical.choice inferInstance)
  ⟨⟨0, 0, fun _ => ((x.1, 0), x.2.1), fun _ => ((x.1, 0), x.2.1), fun _ => 0⟩⟩

variable [Bits D] [Bits PK] [Bits C]

/-- Lemma 29.2(b) for punctured keys: publishing a random string adds the fraction of bad strings. -/
theorem System.Punctured.draw {E : D → System Ω PK R F2 C} (nonneg : 0 ≤ ε)
    (rare : ((unif D).pr fun y => ¬(E y).Punctured s ε) ≤ η) : (System.draw E).Punctured s (ε + η) := by
  -- For a bad string, any simulation will do.
  have each (y : D) : ∃ σ : Ω → Simulation PK C, ¬¬(E y).Punctured s ε → ((unif Ω).pr fun ω => ¬(σ ω).Good s ε) ≤ ε ∧
      Close ε (law (E y).challenger) ((unif Ω).bind fun ω => (σ ω).challengers) := by
    rcases Classical.em ((E y).Punctured s ε) with ⟨σ, good⟩ | bad
    · exact ⟨σ, fun _ => good⟩
    · obtain ⟨σ⟩ := (E y).nonempty_simulation
      exact ⟨fun _ => σ, fun good => (good bad).elim⟩
  obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice each
  refine ⟨fun p => (σ p.1 p.2).publish p.1, ?_, close_draw nonneg rare fun y good => (hσ y good).2⟩
  -- For a good string, a good simulation stays good when the string is added to its keys.
  refine (pr_unif_prod _).trans_le
    (mean_le nonneg rare (fun _ => Law.pr_le_one _ _) fun y good => le_trans ?_ (hσ y good).1)
  refine Law.pr_mono _ fun ω bad (good : (σ y ω).Good s ε) => bad ?_
  exact (good.map (t := 0) (back := fun c => c) ((IsProj.const y).prodMk .id) .id (fun _ => rfl) (fun _ small => small)
    (Nat.mul_one s).le).mono (le_add_of_nonneg_right ((Law.pr_nonneg _ _).trans rare))

theorem System.Punctured.mono {E : System Ω PK R F2 C} (h : E.Punctured s ε) (le : ε ≤ ε') : E.Punctured s ε' := by
  obtain ⟨σ, rare, close⟩ := h
  exact ⟨σ, ((Law.pr_mono _ fun ω bad (good : (σ ω).Good s ε) => bad (good.mono le)).trans rare).trans le,
    close.mono le⟩

/-! ## The two notions -/

/-- Having punctured keys. -/
def Notion.punctured : Notion where
  Holds E s ε := E.Punctured s ε
  mono h le := h.mono le
  pad hΩ hK hR hC h le := h.pad hΩ hK hR hC le
  draw nonneg rare := .draw nonneg rare

/-- Ordinary security against chosen ciphertexts. -/
def Notion.secure : Notion where
  Holds E s ε := E.Secure s ε
  mono h le := fun σ _ A₁ A₂ h₁ h₂ => (h σ A₁ A₂ h₁ h₂).trans le
  pad hΩ hK hR hC h le :=
    h.pad hΩ hK.cut_pad hC.cut_pad hR hK.isProj_pad hC.isProj_pad hC.isProj_cut (by simpa using le)
  draw nonneg rare := System.draw_secure nonneg rare

/-- Two notions for the same scheme. -/
def Notion.and (P Q : Notion) : Notion where
  Holds E s ε := P.Holds E s ε ∧ Q.Holds E s ε
  mono h le := ⟨P.mono h.1 le, Q.mono h.2 le⟩
  pad hΩ hK hR hC h le := ⟨P.pad hΩ hK hR hC h.1 le, Q.pad hΩ hK hR hC h.2 le⟩
  draw nonneg rare := by
    refine ⟨P.draw nonneg (le_trans ?_ rare), Q.draw nonneg (le_trans ?_ rare)⟩
    · exact Law.pr_mono _ fun _ bad good => bad good.1
    · exact Law.pr_mono _ fun _ bad good => bad good.2

end Pke.Cca
