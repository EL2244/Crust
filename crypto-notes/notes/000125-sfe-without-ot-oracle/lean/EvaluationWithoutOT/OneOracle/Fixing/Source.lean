import EvaluationWithoutOT.OneOracle.Fixing.Findings

/-!
# Given some findings, the oracle is a source

Each finding is a conjunction of conditions on single cells, so the cells stay independent. The sessions of a key that
was not found are untouched, and its public key is uniform outside the few that were looked up.
-/

noncomputable section
namespace EvaluationWithoutOT
open Classical

variable {Addr Req Ans : Type} (S : ℕ → Service Addr Req Ans)

/-- The secret keys that were found. -/
def revealedKeys (h : Finset (Finding Addr)) : Finset Key :=
  ((h ×ˢ (Finset.univ : Finset Role)).image fun x => (⟨x.1.header.κ, x.2, x.1.keys x.2⟩ : Key)).filter (Key.Valid S)

/-- The condition that the findings put on one cell. -/
def Permits (h : Finset (Finding Addr)) : Cell Addr → ℕ → Prop
  | .gen k, v => ∀ f ∈ h, f.header.κ = k.κ → k.Valid S → (v = f.header.pk k.role ↔ k.val = f.keys k.role)
  | .data κ sk a, v => ∀ f ∈ h, f.header.κ = κ → f.keys = sk → ∀ w, f.cell = some (a, w) → v = w

variable {S} {h : Finset (Finding Addr)} {s : ℕ} {k : Key}

theorem mem_revealedKeys :
    k ∈ revealedKeys S h ↔ (∃ f ∈ h, f.header.κ = k.κ ∧ f.keys k.role = k.val) ∧ k.Valid S := by
  simp only [revealedKeys, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  refine and_congr_left fun _ => ⟨?_, fun ⟨f, hf, e, e'⟩ => ⟨(f, k.role), hf, Key.ext e rfl e'⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨x.1, hx, rfl, rfl⟩

theorem card_revealedKeys : (revealedKeys S h).card ≤ h.card * 2 :=
  (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp))

/-- The findings hold exactly if each cell meets its own condition. -/
theorem all_findings_eq : (findings S s).All h = fun O => ∀ c, Permits S h c (O c) := by
  refine funext fun O => propext ⟨fun all c => ?_, fun box f hf => ⟨fun j a => ?_, fun a v e => ?_⟩⟩
  · rcases c with ⟨κ, j, a⟩ | ⟨κ, sk, a⟩
    · rintro f hf rfl valid
      exact and_congr_right_iff.1 (Finding.Holds.keys (all f hf) j a) valid
    · rintro f hf rfl rfl
      exact Finding.Holds.cell (all f hf) a
  · exact and_congr_right (box (.gen ⟨f.header.κ, j, a⟩) f hf rfl)
  · exact box (.data f.header.κ f.keys a) f hf rfl rfl v e

/-- The public key of a key that was not found is uniform outside the public keys that were looked up. -/
theorem given_map_gen (pos : 0 < (tablesLaw S s).pr ((findings S s).All h)) (le : k.κ ≤ s) (valid : k.Valid S)
    (new : k ∉ revealedKeys S h) : ((findings S s).given h).map (· (.gen k)) =
      (uniformBelow ((S k.κ).publicKeys k.κ)).cond fun v => ¬∃ f ∈ h, f.header.κ = k.κ ∧ f.header.pk k.role = v := by
  rw [all_findings_eq] at pos
  rw [Evidence.given, all_findings_eq]
  refine ((indepCells_tablesLaw S s).map_cond_box pos (T := {.gen k}) fun x y e => e _ rfl).trans ?_
  rw [show uniformBelow ((S k.κ).publicKeys k.κ) = _ from (tablesLaw_map_live (c := .gen k) valid le).symm,
    Law.cond_map]
  have other (f) (hf : f ∈ h) (e : f.header.κ = k.κ) : k.val ≠ f.keys k.role := fun e' =>
    new (mem_revealedKeys.2 ⟨⟨f, hf, e, e'.symm⟩, valid⟩)
  congr 2
  refine funext fun O => propext ⟨fun box ⟨f, hf, e, e'⟩ => other f hf e ((box _ rfl f hf e valid).1 e'.symm), ?_⟩
  rintro avoids _ rfl f hf e -
  exact iff_of_false (fun e' => avoids ⟨f, hf, e, e'.symm⟩) (other f hf e)

/-- If a finding names the key `k`, then `k`, and no other key, has the public key in the finding. -/
theorem exists_publicKey_of_revealed (pos : 0 < (tablesLaw S s).pr ((findings S s).All h))
    (revealed : k ∈ revealedKeys S h) : ∃ pk, ∀ O ∈ ((findings S s).given h).support, ∀ a < (S k.κ).keys,
      (O (.gen ⟨k.κ, k.role, a⟩) = pk ↔ a = k.val) := by
  obtain ⟨⟨f, hf, sameκ, names⟩, -⟩ := mem_revealedKeys.1 revealed
  refine ⟨f.header.pk k.role, fun O hO a valid => ?_⟩
  have permitted : ∀ c, Permits S h c (O c) := (congrFun all_findings_eq O).mp ((Law.mem_support_cond pos).1 hO).2
  exact names ▸ permitted (.gen ⟨k.κ, k.role, a⟩) f hf sameκ valid

/-- **Given any findings, the oracle is a source.** -/
theorem isSource_given (pos : 0 < (tablesLaw S s).pr ((findings S s).All h)) :
    IsSource S s ((findings S s).given h) (revealedKeys S h) where
  indep := by
    rw [all_findings_eq] at pos
    rw [Evidence.given, all_findings_eq]
    exact (indepCells_tablesLaw S s).cond_box pos
  fixed k revealed O hO O' hO' := by
    obtain ⟨pk, only⟩ := exists_publicKey_of_revealed pos revealed
    have valid := (mem_revealedKeys.1 revealed).2
    exact ((only O hO _ valid).2 rfl).trans ((only O' hO' _ valid).2 rfl).symm
  distinct O hO p a b revealed _ keyA keyB := by
    obtain ⟨pk, only⟩ := exists_publicKey_of_revealed pos revealed
    exact ((only O hO b keyB.1).1 (keyB.2.trans (keyA.2.symm.trans ((only O hO a keyA.1).2 rfl)))).symm
  alike κ le j a validA b validB newA newB := by
    rw [given_map_gen (k := ⟨κ, j, a⟩) pos le validA newA, given_map_gen (k := ⟨κ, j, b⟩) pos le validB newB]
  fresh := by
    intro κ le sk valid ⟨j, new⟩
    rw [all_findings_eq] at pos
    rw [Evidence.given, all_findings_eq]
    refine ((indepCells_tablesLaw S s).map_cond_box pos (T := Set.range (Cell.data κ sk)) (f := (session · κ sk))
      fun x y e => funext fun a => e _ ⟨a, rfl⟩).trans ?_
    rw [Law.cond_eq_self]
    · exact tablesLaw_map_session le valid
    · rintro O - _ ⟨a, rfl⟩ f hf e e'
      exact (new (mem_revealedKeys.2 ⟨⟨f, hf, e, congrFun e' j⟩, valid j⟩)).elim

private theorem room_for_publicKeys (S : Service Addr Req Ans) (κ : ℕ) : S.keys ^ 4 + S.keys ≤ S.publicKeys κ :=
  le_trans (by ring_nf; omega) (S.le_publicKeys κ)

/-- If there are no more findings at its security parameter than keys, a public key that was not found is still
unpredictable. -/
theorem given_spread (pos : 0 < (tablesLaw S s).pr ((findings S s).All h)) (le : k.κ ≤ s) (valid : k.Valid S)
    (new : k ∉ revealedKeys S h) {h' : Finset (Finding Addr)} (sub : ∀ f ∈ h, f.header.κ = k.κ → f ∈ h')
    (few : h'.card ≤ (S k.κ).keys) (v : ℕ) :
    ((findings S s).given h).pr (· (.gen k) = v) ≤ 1 / ((S k.κ).keys : ℝ) ^ 4 := by
  have posM := (S k.κ).publicKeys_pos k.κ
  have realM : (0 : ℝ) < (S k.κ).publicKeys k.κ := Nat.cast_pos.2 posM
  have posN : (0 : ℝ) < (S k.κ).keys := Nat.cast_pos.2 (Nat.zero_lt_of_lt valid)
  have room : (S k.κ).keys ^ 4 + (h'.image (·.header.pk k.role)).card ≤ (S k.κ).publicKeys k.κ :=
    (Nat.add_le_add_left (Finset.card_image_le.trans few) _).trans (room_for_publicKeys ..)
  have likely : ((S k.κ).keys : ℝ) ^ 4 / (S k.κ).publicKeys k.κ ≤
      (uniformBelow ((S k.κ).publicKeys k.κ)).pr fun v => ¬∃ f ∈ h, f.header.κ = k.κ ∧ f.header.pk k.role = v := by
    rw [Law.pr_not, le_sub_iff_add_le]
    refine (add_le_add le_rfl (pr_uniformBelow_le posM (h'.image (·.header.pk k.role))
      fun v _ ⟨f, hf, e, e'⟩ => Finset.mem_image.2 ⟨f, sub f hf e, e'⟩)).trans ?_
    rw [← add_div, div_le_one realM]
    exact_mod_cast room
  rw [← Law.pr_map _ (fun O : Tables Addr => O (.gen k)) (· = v), given_map_gen pos le valid new]
  refine (Law.pr_cond_le (lt_of_lt_of_le (by positivity) likely) _).trans ?_
  refine (div_le_div₀ (by positivity) (pr_uniformBelow_eq_le posM v) (by positivity) likely).trans_eq ?_
  field_simp

end EvaluationWithoutOT
