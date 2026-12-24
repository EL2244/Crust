import OTCombiners.Attack.LargeLengths
import OTCombiners.Background.LocallyConstant
import OTCombiners.Background.ProductMeasure
/-!
# Small lengths, and lengths that the protocol never uses (Section 6.1)

The paper treats a short injection as one cell. Here the adversaries begin by reading all short injections. Once these
are fixed, what is left is a protocol that uses finitely many ideal OTs, all of large length, and they attack that.
-/
noncomputable section
namespace OTCombiners
open Function (updateFinset)

variable {ι K : Type} {len : ι → ℕ} {s : Shape} {κ t : ℕ} {P : World len × (K → Bool) → OT s}

/-! ## A protocol uses only finitely many ideal OTs -/

theorem Computes.isLocallyConstant_world {α : Type} {mayInvert : ι → Prop} {f : World len × (K → Bool) → α} {n : ℕ}
    (h : Computes (withHash mayInvert) f n) (H : K → Bool) : IsLocallyConstant fun π : World len => f (π, H) :=
  (h.reindex fun π => (π, H)).isLocallyConstant fun
    | .inl q => isLocallyConstant_oracle mayInvert q
    | .inr v => .const [H v]

/-- There are finitely many executions, and each reads a finite part of the oracle. By compactness, no bound on the
lengths is needed. -/
theorem FewQueries.exists_finset [Finite K] (few : FewQueries P κ t) :
    ∃ S : Finset ι, ∀ H Z, DependsOn (fun π : World len => (P (π, H)).insecurity Z κ) S := by
  have next (H v hv) := (few.next v hv).isLocallyConstant_world H
  have views : IsLocallyConstant fun (π : World len) H p e => (P (π, H)).view κ p e :=
    .pi fun H => .pi fun p => .pi (OT.isLocallyConstant_view (next H) p)
  have errors : IsLocallyConstant fun (π : World len) H => (P (π, H)).error κ :=
    .pi fun H => OT.isLocallyConstant_error (next H) fun v hv => (few.output v hv).isLocallyConstant_world H
  refine (views.prodMk errors).exists_dependsOn.imp fun S hS H Z π π' agree => ?_
  have same := hS agree
  simp only [Prod.mk.injEq, funext_iff] at same
  simp only [OT.insecurity, OT.advantage, same.1, same.2]

theorem FewQueries.isLocallyConstant_insecurity [Finite K] (few : FewQueries P κ t) {mayInvert : Party → ι → Prop}
    {q : ℕ} {Z : World len × (K → Bool) → Party → View → Bool}
    (hZ : ∀ p v, Computes (withHash (mayInvert p)) (Z · p v) q) :
    IsLocallyConstant fun π : World len => (unif (K → Bool)).ex fun H => (P (π, H)).insecurity (Z (π, H)) κ := by
  refine .ex _ fun H => ?_
  have next (v hv) := (few.next v hv).isLocallyConstant_world H
  have advantage (p) := OT.isLocallyConstant_advantage next p fun v _ => (hZ p v).isLocallyConstant_world H
  exact ((advantage .alice).add (advantage .bob)).add
    (OT.isLocallyConstant_error next fun v hv => (few.output v hv).isLocallyConstant_world H)

/-! ## Reading the small lengths -/

/-- Fixing some of the ideal OTs leaves a protocol that uses the others. -/
theorem FewQueries.fix [DecidableEq ι] (few : FewQueries P κ t) (S : Finset ι) (π : World len) :
    FewQueries (fun w : World (fun i : S => len i) × (K → Bool) => P (updateFinset π S w.1, w.2)) κ t := by
  have answer : ∀ q, Computes (withHash fun _ => False) (fun w : World (fun i : S => len i) × (K → Bool) =>
      withHash (fun _ => False) (updateFinset π S w.1, w.2) q) 1 := by
    rintro (⟨i, q⟩ | v)
    · by_cases h : i ∈ S
      · exact (Computes.query (.inl ⟨⟨i, h⟩, q⟩)).congr fun w => by simp [withHash, oracle, updateFinset, h]
      · exact (Computes.const ((π i).answer False q)).congr fun w => by simp [withHash, oracle, updateFinset, h]
    · exact .query (Sum.inr v)
  exact ⟨few.messages, fun v hv => (((few.next v hv).reindex _).comp answer).mono (by omega),
    fun v hv => (((few.output v hv).reindex _).comp answer).mono (by omega)⟩

/-- The number of queries to `Msg` that read a whole ideal OT. -/
def tableSize (n : ℕ) : ℕ := Fintype.card (Option (Word n) × Input n)

theorem computes_restrict (mayInvert : ι → Prop) (S : Finset ι) :
    Computes (withHash mayInvert) (fun (w : World len × (K → Bool)) (i : S) => w.1 i) (∑ i ∈ S, tableSize (len i)) := by
  let cells := S.sigma fun i => (Finset.univ : Finset (Option (Word (len i)) × Input (len i)))
  refine ((Computes.listMap cells.toList fun c => .query (.inl ⟨c.1, .msg c.2.1 c.2.2⟩)).of_factorsThrough ?_).mono ?_
  · intro w w' same
    funext i τ
    exact Function.Embedding.ext fun x => List.ofFn_injective (List.map_inj_left.1 same ⟨i, τ, x⟩ (by simp [cells]))
  · rw [mul_one, Finset.length_toList, Finset.card_sigma]
    exact le_rfl

/-- Theorem 6.1 for any family of ideal OTs of which finitely many are small. -/
theorem attack_of_small [Countable ι] [Finite K] (owner : ι → Party) (pos : 0 < t) (small : Finset ι)
    (large : ∀ i ∉ small, (3 * t) ^ 9 ≤ 2 ^ len i) (few : FewQueries P κ t) :
    ∃ Z : World len × (K → Bool) → Party → View → Bool,
      (∀ p v, Computes (withHash (owner · = p)) (Z · p v) (∑ i ∈ small, tableSize (len i) + (3 * t) ^ 24)) ∧
      1 / 2 - 300 / (t : ℝ) ≤
        ∫ π, (unif (K → Bool)).ex (fun H => (P (π, H)).insecurity (Z (π, H)) κ) ∂randomWorld := by
  classical
  obtain ⟨used, only⟩ := few.exists_finset
  -- For each value `σ` of the small ideal OTs there is an attack on the large ones that are used.
  choose A queries succeeds using fun σ : World fun i : small => len i =>
    attack_of_large (fun i : ↥(used \ small) => owner i) pos (fun i => large i (Finset.mem_sdiff.1 i.2).2)
      (few.fix (used \ small) (updateFinset (Classical.arbitrary (World len)) small σ))
  let largePart (w : World len × (K → Bool)) : World (fun i : ↥(used \ small) => len i) × (K → Bool) :=
    (fun i => w.1 i, w.2)
  have computes (p : Party) (v : View) :
      Computes (withHash (owner · = p)) (fun w : World len × (K → Bool) => A (fun i => w.1 i) (largePart w) p v)
        (∑ i ∈ small, tableSize (len i) + (3 * t) ^ 24) := by
    refine (computes_restrict _ small).bind (g := fun σ w => A σ (largePart w) p v) fun σ =>
      (((queries σ p v).reindex largePart).comp (m := 1) ?_).mono (by omega)
    rintro (⟨i, q⟩ | v)
    exacts [.query (Sum.inl (⟨i.1, q⟩ : Σ i, Query (len i))), .query (Sum.inr v)]
  let Z (w : World len × (K → Bool)) := A (fun i => w.1 i) (largePart w)
  refine ⟨Z, computes, le_integral_of_updateFinset (few.isLocallyConstant_insecurity (Z := Z) computes).integrable
    (used \ small) fun π => (succeeds fun i => π i).trans_eq ?_⟩
  rw [ex_unif_pair]
  refine Law.ex_congr _ fun ρ => Law.ex_congr _ fun H =>
    (only H _ (y := updateFinset π (used \ small) ρ) fun i (hi : i ∈ used) => ?_).trans ?_
  · by_cases h : i ∈ small <;> simp [updateFinset, h, hi]
  · refine congrArg (OT.insecurity _ · κ) (congrArg₂ A (funext fun i => ?_) (Prod.ext ?_ rfl))
    · simp [updateFinset]
    · exact (Function.restrict_updateFinset π ρ).symm

end OTCombiners
