import ThreeXors.IndependentFactors.RunningTime.ListingShiftCandidates
import ThreeXors.IndependentFactors.RunningTime.ShiftCutsAndWindows
import ThreeXors.IndependentFactors.Shifts.Reduction.NamesFromNumberings

/-! # Choosing a naming in polynomial time

A naming (Definition 26.18) consists of injective maps, which exist by counting. They can also be computed in polynomial
time (`USetting.exists_named`): list the rough objects of each kind, list the names, and match positions, as in Lemma
29.8(e). -/

open scoped Classical

noncomputable section

namespace Pke.Unif.UFew

variable {α : Type} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Finite (γ a)]
  {P : ∀ a, β a → Prop} {c : α → Prop} {U k : α → ℕ}

/-- There is a computable map from the elements satisfying `P` to a listed type that is injective whenever the decidable
condition `c` holds. Only then must the elements be listed, and few enough. -/
theorem exists_injOn_cond [ne : ∀ a, Nonempty (γ a)] (hc : PDec e c) (h : UFew (sub e c) fun p => P p.1)
    (hγ : Listed e γ) (few : ∀ a, c a → CardLe (U a) {x // P a x} (k a)) (le : ∀ a, c a → U a ^ k a ≤ Nat.card (γ a)) :
    ∃ f : ∀ a, β a → γ a, PTime (ext e β) (fun p => f p.1 p.2) ∧ ∀ a, c a → Set.InjOn (f a) {x | P a x} := by
  obtain ⟨f, hf, good⟩ := (cond hc h).exists_injOn_mapsTo (univ hγ) (fun a => ⟨(ne a).some, trivial⟩) fun a => by
    by_cases ha : c a
    · simpa [ha] using (few a ha).le.trans (le a ha)
    · simp [ha]
  exact ⟨f, hf, fun a ha => (good a).1.mono fun _ => And.intro ha⟩

end Pke.Unif.UFew

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Shift.Setting Unif

variable {α : Type} {e : α → Unif.Tree} {T : α → Setting} [∀ a, (T a).IsCoded] (h : USetting e T)
include h

/-- The vertex whose name a vertex takes. Above the leaves, the two trees of an item share their names. -/
@[ptime] theorem USetting.merge {ν : ∀ a, Node (T a)} (hν : PTime e ν) : PTime e fun a => (ν a).merge := by
  refine PTime.congr (f := fun a => match (ν a).1 with
    | .rek y z K s => (.rek y z K (if y.plane.chain = .inp ∧ (ν a).2.length < (T a).d₀ then 0 else s), (ν a).2)
    | _ => ν a) (by ptimes) fun a => ?_
  obtain ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ := ν a <;> rfl

/-- If there are enough names of every kind, then some naming meets all requirements and is computable in polynomial
time. The juntas are numbered first, because their numbers are part of the items. The other maps are chosen
independently. -/
theorem USetting.exists_named {k u i j : α → ℕ} {c : ℕ} (small : ∀ a, (T a).Small (k a) (u a) (i a) (j a) c)
    {ty₀ : ∀ a, (T a).Ty} (hty₀ : PTime e ty₀) (ε : ∀ a, (T a).Ty ≃ Fin (Fintype.card (T a).Ty))
    (hε : PTime (ext e fun a => (T a).Ty) fun q => ε q.1 q.2)
    (cell : ∀ a (f : Fam (T a).R) (i n : ℕ) (ty : (T a).Ty), n % Fintype.card (T a).Ty = ε a ty →
      Lit.part true ((T a).L.cell (T a).me f i n).1 ((T a).L.cell (T a).me f i n).2 =
        (T a).law.cell ((T a).src ((T a).lastOpenedClass f i, [])) ty)
    (nK : ∀ a, 2 ^ expFormat c * Fintype.card (T a).Ty ≤ (T a).p.nK)
    (nLeg : ∀ a, (2 ^ u a) ^ expUnknown c ≤ (T a).A.nLeg)
    (long : ∀ a, ∀ n ≤ (T a).R, expDebt c (i a) (j a) n * u a ≤ (T a).m n)
    (chunks : ∀ a, (2 ^ u a) ^ expAll c (i a) (j a) (T a).R ≤ Nat.card (T a).Chunks) :
    ∃ nm : ∀ a, Names (T a), ULedger e (fun a => ⟨T a, nm a⟩) ∧ ∀ a, (Ledger.mk (T a) (nm a)).Named := by
  -- Number the juntas, then the pairs of wires, and the formats.
  obtain ⟨sel, csel, hsel⟩ :=
    h.few_roughJunta.exists_injOn_lt (fun a => (small a).allJuntas) fun a => (small a).le_half_indices (nLeg a)
  have hp : PTime (ext e fun a => Sel (T a)) fun q => 2 * sel q.1 q.2 := (PTime.const 2).mulNat csel
  obtain ⟨pair, cpair, hpair⟩ := (h.few_roughPair (p₀ := fun a s => 2 * sel a s) hp).exists_injOn_lt
    (fun a => (small a).pairs _) fun a => (small a).le_half_indices (nLeg a)
  obtain ⟨kind, ckind, hkind⟩ :=
    (h.few_roughFormat c).exists_injOn_lt (fun a => (small a).toBounded.cardLe_formats) fun _ => le_rfl
  -- Name the vertices, the pairs of a vertex and a string, and the bins.
  have nodes :=
    h.few_roughVertex (h.few_roughBefore_of_ptime c (p₀ := fun a s => 2 * sel a s) hp h.R.succ fun _ => le_rfl)
  have targets := h.few_roughBin (p₀ := fun a s => 2 * sel a s) hp
  obtain ⟨node, cnode, hnode⟩ := nodes.exists_injOn h.chunks (fun a => (small a).allVertices _) chunks
  obtain ⟨step, cstep, hstep⟩ := (nodes.prod ((UFew.le h.R).ex (R := fun a n (w : List Bool) => w.length ≤ (T a).m n)
    (h.weaken.fewWords .var))).exists_injOn h.chunks (fun a => (small a).allSteps _) chunks
  obtain ⟨tgt, ctgt, htgt⟩ := targets.exists_injOn h.chunks (fun a => (small a).allBins _) chunks
  have : ∀ a, Nonempty (T a).Chunks := fun a => ⟨tgt a (.win .empty, .pair fun _ => none)⟩
  -- The other maps are chosen for each pass. First come the bit strings of the unknown terms.
  have h' : USetting (ext e fun _ => ℕ) fun q => T q.1 := h.weaken
  have pass : PDec (ext e fun _ => ℕ) fun q => q.2 ≤ (T q.1).R := by ptime
  have hp' := hp.pull (fun q : Σ q : {q : Σ _, ℕ // q.2 ≤ (T q.1).R}, Sel (T q.1.1) => ⟨q.1.1.1, q.2⟩)
    (e' := ext (sub (ext e fun _ => ℕ) _) _) (by ptree)
  obtain ⟨word, cword, hword⟩ := UFew.exists_injOn_cond (γ := fun q : Σ _ : α, ℕ => Fin ((T q.1).m q.2) → Bool)
    (P := fun q : Σ _ : α, ℕ => RoughTermIn c (2 * sel q.1 ·) (RoughBefore c (2 * sel q.1 ·) q.2)) pass
    (h'.restrict.few_roughTermIn c hp'
      (h'.restrict.few_roughBefore_of_ptime c hp' PTime.var.restrict fun q => Nat.le_succ_of_le q.2))
    (.pi (.fin (h'.m .var)) (.const _) (by simpa using (h'.two_pow_m .var).pbound))
    (fun q _ => (small q.1).debts _ _) fun q hq => Small.le_card_words (long _ _ hq)
  -- Then the names inside the sharings: for a bin with a product of a pad, and for a bin with a share.
  have summed {I : α → ℕ → Type} [∀ a n, Coded (I a n)] [∀ a n, Finite (I a n)]
      (hI : Unif.Listed (ext e fun _ => ℕ) fun q => I q.1 q.2)
      (few : ∀ a, ∀ n ≤ (T a).R, CardLe (2 ^ u a) (I a n) (4 * c)) :=
    UFew.exists_injOn_cond (P := fun (q : Σ _ : α, ℕ) (x : Tg (T q.1) × I q.1 q.2) => RoughBin (2 * sel q.1 ·) x.1) pass
      ((targets.weaken.prod (.univ hI)).congr fun _ _ => (and_iff_left trivial).symm).restrict h'.chunks
      (fun q hq => (small q.1).overBins _ (few _ _ hq)) fun q _ => chunks q.1
  obtain ⟨top, ctop, htop⟩ := summed (h'.topProds .var) fun a n hn => ((small a).topProds hn).mono
  obtain ⟨out, cout, hout⟩ := summed (h'.outs .var) fun a n hn => (small a).outs hn
  -- These injective maps give a naming. It remains to compute its strings, its indices of unknowns and its numbers of
  -- formats.
  let N (a) : Shift.Numbering (T a) :=
    ⟨sel a, pair a, kind a, fun n => word ⟨a, n⟩, node a, step a, tgt a, fun n => top ⟨a, n⟩, fun n => out ⟨a, n⟩⟩
  refine ⟨fun a => (N a).names (ty₀ a) (ε a ·),
    ⟨h, cnode⟪fun q => ⟨q.1, q.2.merge⟩⟫, cstep, ?_, ?_, ?_, ctgt,
    ctop⟪fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩⟫, cout⟪fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩⟫, hty₀⟩,
    fun a => Numbering.Injective.named ⟨hsel a, hpair a, hkind a, fun n => hword ⟨a, n⟩, hnode a, hstep a, htgt a,
      fun n => htop ⟨a, n⟩, fun n => hout ⟨a, n⟩⟩ (small a).toBounded _ _ (cell a) (nK a)⟩
  · have := cword.pull (e' := ext e fun a => Debt (T a)) (fun q => ⟨⟨q.1, q.2.1.use.pass⟩, q.2⟩) (by ptree)
    exact PTime.ofFn (by ptime) this.unlam
  · simp only [Numbering.names, N]
    unfold Numbering.pay
    ptimes
  · simp only [Numbering.names, N]
    ptime

end Pke.IndependentFactors.Time
