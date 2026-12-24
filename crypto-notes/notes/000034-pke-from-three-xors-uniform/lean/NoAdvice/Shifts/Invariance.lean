import NoAdvice.Shifts.Reduction

/-! # Invariance under shifts

The second long reduction of Three XORs runs without advice. It remains to choose the names of its tables. The scheme
computes most of them already, since they determine the spaces of the seed. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Setting Whole

/-- **Invariance under shifts, for algorithms** (Proposition 19.7). The spaces V of the public seed are computed without
the gates of the circuits. Wherever the tools are secure and the circuits hard, no algorithm notices a shift of the
noise. The numerical hypotheses are those of `exists_computable_aggregate_spaces` in Three XORs. -/
theorem secure_shifts {α : Type} {e : α → Unif.Tree} {T : α → Engine} [∀ a, (T a).toSetting.IsCoded]
    [∀ a, Coded (T a).Pb] {Γ : ∀ a, (T a).Circ} {τ : ∀ a, Lane.Tools (T a).σ} [∀ a s, ((τ a).fall s).IsCoded]
    {k u i j x m : α → ℕ} {c : ℕ} (ledger : ULedger e fun a => (T a).toLedger) (hΓ : Time.UCirc e Γ) (hτ : UTools e τ)
    (hx : PTime e x) (points : PBound e fun a => 2 ^ (T a).n) (small : ∀ a, (T a).Small (k a) (u a) (i a) (j a) c)
    (room : ∀ a, (T a).Room (τ a) (u a) (i a) (j a) c (x a) (m a))
    (depth : ∀ a, (Γ a).e₀ + (Γ a).d + 1 ≤ (T a).E ∧ (T a).t + 1 ≤ (T a).E) (inp : ∀ a, (T a).Inp)
    (good : ∀ a, (τ a).Good (T a).B.me)
    (edges : ∀ a, Fintype.card (T a).C.Chunk ^ (8 * x a) ≤ (T a).B.nH true)
    (areas : ∀ a, Lane.areas (x a) (τ a).b (m a) ≤ Fintype.card (T a).C.Area) :
    ∃ (ι : α → Type) (_ : ∀ a, Fintype (ι a)) (_ : ∀ a, Coded (ι a)) (V : ∀ a, ι a → Keys.Sub (T a).X),
      Unif.Listed e ι ∧ USpan (ext e ι) (fun q => V q.1 q.2) ∧
      (∀ a, Fintype.card (ι a) ≤ seedBound c (τ a).b (T a).L₀ (T a).L.nI) ∧
      ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} (φ : α' → α) {idx : α' → ℕ}, (PTree e' fun a => e (φ a)) →
        ShiftLaws e' (fun a => (T (φ a)).toSetting) (fun a => τ (φ a)) idx →
        HardParts e' (T := fun a => (T (φ a)).toSetting) (fun a => Γ (φ a)) →
        SecureShifts e' (fun a => V (φ a)) (fun a => (T (φ a)).A.chart) (fun a => (T (φ a)).B.chart) none := by
  -- The edges are numbered, and the names chosen, as in the scheme.
  have few (a pa) : ((T a).laneData (Γ a) (inp a) pa).Few (x a) :=
    Engine.few_laneData (S := T a) (small a) _ _ pa (room a).base (room a).le (room a).depth
  have words := ledger.setting.chunks
  have chunks : PBound e fun a => Fintype.card (T a).C.Chunk ^ x a := words.pbound_card.of_le fun a => by
    have := (Lane.le_areas ..).trans (areas a)
    simpa [Nat.card_fun] using Nat.pow_le_pow_right (two_pos.trans_le (few a 0).two_le)
      (show x a ≤ Fintype.card (T a).C.Area by omega)
  obtain ⟨pa, data, numbered⟩ := (ULedger.programs (S := T) ledger hΓ (chunks.of_le fun a => (room a).depth)
    (ok := inp) (pa := fun _ => 0)).exists_numbered (fun a => few a 0) edges
  replace data : UData e fun a => (T a).laneData (Γ a) (inp a) (pa a) := data
  obtain ⟨ν, names, hν⟩ := data.exists_names (fun a => Lane.Data.outputs (T a).B) hx words (fun a => few a _)
    (fun a => (room a).words) areas
  -- Three of the names occur only in the proof of security. The reduction needs them too, so we compute them.
  let _ (a) := Lane.Data.instIsCodedGeo ((T a).laneData (Γ a) (inp a) (pa a)) (Lane.Data.outputs (T a).B)
  have nodes := ledger.setting.sys.nodes.prod ledger.setting.J
  obtain ⟨node, hnode⟩ := (nodes.prod (nodes.prod nodes)).exists_embedding words fun a =>
    Nat.card_le_card_of_injective _ (hν a).1.node
  obtain ⟨debt, hdebt⟩ := (data.geo fun a => Lane.Data.outputs (T a).B).debts.exists_embedding words fun a =>
    Nat.card_le_card_of_injective _ (hν a).1.debt
  obtain ⟨blank, hblank, -⟩ := PDec.exists_ptime (p := fun _ _ => True) words (.const True)
    fun a => ⟨(ν a).blank, trivial⟩
  let S (a) : Whole :=
    ⟨T a, Γ a, depth a, inp a, pa a, τ a, { ν a with node := node a, debt := debt a, blank := blank a }, numbered a,
      good a, { (hν a).1 with node := (node a).injective, debt := (debt a).injective }⟩
  have engine : Shifts.UEngine e T := ⟨ledger, ledger.setting.points.tables (points.of_le fun _ => by simp)⟩
  have whole : Shifts.UWhole e S := ⟨engine, data,
    data.coding hτ ⟨names.steps, names.bits, names.home, names.name, names.comp⟩, hnode, hdebt, hblank⟩
  have pairs (a) : Fintype.card (S a).Tri ≤ 2 ^ (S a).n :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (few_two_pow (S := S a) (small a) (room a) { (hν a).2 with }).tri
  refine ⟨fun a => (S a).Seed, inferInstance, _, fun a => (S a).seedSpace, whole.seeds, whole.seedSpace,
    fun a => Whole.card_seed_le (S := S a) (small a).toBounded, fun α' _ e' φ idx hφ laws hard => ?_⟩
  have shape : Time.UCirc e' (T := fun a => (T (φ a)).toSetting) fun a => Γ (φ a) :=
    ⟨hΓ.dcInp.pull φ hφ, hΓ.padInp.pull φ hφ, hΓ.out.pull _ (hφ.ext_map _), hΓ.v₀.pull φ hφ⟩
  exact (Shifts.whole_shifts (S := fun a => S (φ a)) (whole.pull φ hφ) shape laws hard fun a => pairs (φ a) :)

end NoAdvice
