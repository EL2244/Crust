import ThreeXors.IndependentFactors.Shifts.Reduction.CountingByPass

/-! # There is a naming (a form of Lemma 27.18(d))

A `Numbering` assigns numbers and strings to juntas, vertices, unknown terms and the other objects. If it is injective
on the rough objects, it gives a naming that meets the conditions of the reduction (`Injective.named`). In a small
setting the rough objects are few, so such a numbering exists once there are enough names (`exists_named`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Setting

/-- One exponent for all the sets that are named by chunk strings. -/
def expAll (c a b R : ℕ) : ℕ := 2 * expRoot c a b (R + 1)

/-- Identifies the vertices of the two trees of an item above the leaves, which are to share their names. -/
def Node.merge {T : Setting} : Node T → Node T
  | (.rek y a K e, β) => (.rek y a K (if y.plane.chain = .inp ∧ β.length < T.d₀ then 0 else e), β)
  | ν => ν

/-- `Node.merge` does not affect named vertices. -/
theorem Ledger.IsNamed.merge {S : Ledger} {ν : Node S.toSetting} (h : S.IsNamed ν) : ν.merge = ν := by
  obtain ⟨r, β⟩ := ν
  cases r <;> try rfl
  exact congrArg (Root.rek _ _ _ ·, β) (ite_eq_right fun e => (h.2.2 _ _ (ite_eq_left e.1)).not_gt e.2)

/-- The maps from which a naming is built: numbers for juntas, pairs of wires and formats, bit strings for unknown
terms, and chunk strings for the rest. -/
structure Numbering (T : Setting) : Type where
  sel : Sel T → ℕ
  pair : (Bool → Option (Wire T)) → ℕ
  kind : BatchFormat T → ℕ
  word : ∀ n, Debt T → Fin (T.m n) → Bool
  node : Node T → T.Chunks
  step : Node T × List Bool → T.Chunks
  tgt : Tg T → T.Chunks
  top : ∀ i, Tg T × (T.stair i).TopProd T.Short → T.Chunks
  out : ∀ i, Tg T × (T.stair i).Out T.ht T.Short T.NodeSets → T.Chunks

namespace Numbering

variable {T : Setting} (N : Numbering T) {k c : ℕ}

/-- The index of an unknown: odd for a pair of wires and even for a junta. -/
def pay : Payee T → ℕ
  | .pair g => 2 * N.pair g + 1
  | .sel s => 2 * N.sel s

/-- The naming that a numbering gives, where `e` numbers the types. -/
def names (ty₀ : T.Ty) (e : T.Ty → ℕ) : Names T where
  node ν := N.node ν.merge
  step ν x := N.step (ν, x)
  word d := ⟨List.ofFn (N.word d.1.use.pass d), List.length_ofFn.le⟩
  pay := N.pay
  kind x ty := N.kind x * Fintype.card T.Ty + e ty
  tgt := N.tgt
  top := N.top
  out := N.out
  ty₀ := ty₀

/-- The maps are injective on the rough objects, and in range. The indices of the juntas come first, since they decide
which other objects are rough. -/
structure Injective (c : ℕ) : Prop where
  sel : Set.InjOn N.sel {s | RoughJunta s} ∧ ∀ s, N.sel s < T.A.nLeg / 2
  pair : Set.InjOn N.pair {g | RoughPair (2 * N.sel ·) g} ∧ ∀ g, N.pair g < T.A.nLeg / 2
  kind : Set.InjOn N.kind {x | RoughFormat c x} ∧ ∀ x, N.kind x < 2 ^ expFormat c
  word : ∀ n ≤ T.R, Set.InjOn (N.word n) {d | RoughTermIn c (2 * N.sel ·) (RoughBefore c (2 * N.sel ·) n) d}
  node : Set.InjOn N.node {ν | RoughVertex (RoughBefore c (2 * N.sel ·) (T.R + 1)) ν}
  step : Set.InjOn N.step {x | RoughVertex (RoughBefore c (2 * N.sel ·) (T.R + 1)) x.1 ∧ ∃ i ≤ T.R, x.2.length ≤ T.m i}
  tgt : Set.InjOn N.tgt {y | RoughBin (2 * N.sel ·) y}
  top : ∀ i ≤ T.R, Set.InjOn (N.top i) {x | RoughBin (2 * N.sel ·) x.1}
  out : ∀ i ≤ T.R, Set.InjOn (N.out i) {x | RoughBin (2 * N.sel ·) x.1}

variable {N}

/-- Different rough unknowns get different indices. -/
theorem Injective.pay (h : N.Injective c) : Set.InjOn N.pay {π | RoughUnknown (2 * N.sel ·) π} := by
  rintro (x | s) hx (x' | s') hx' e <;> simp only [Numbering.pay] at e
  exacts [congrArg _ (h.pair.1 hx hx' (by omega)), by omega, by omega, congrArg _ (h.sel.1 hx hx' (by omega))]

/-- The index of an unknown is in range. -/
theorem Injective.pay_lt (h : N.Injective c) : ∀ π, N.pay π < T.A.nLeg
  | .pair g => by have := h.pair.2 g; simp only [Numbering.pay]; omega
  | .sel s => by have := h.sel.2 s; simp only [Numbering.pay]; omega

/-- An injective numbering gives a correct naming. The hypothesis `cell` says that the cell of a noise product depends
on its kind modulo the number of types. -/
theorem Injective.named (h : N.Injective c) (hc : T.Bounded k c) (ty₀ : T.Ty) (e : T.Ty ≃ Fin (Fintype.card T.Ty))
    (cell : ∀ (f : Fam T.R) (i n : ℕ) (ty : T.Ty), n % Fintype.card T.Ty = e ty →
      Lit.part true (T.L.cell T.me f i n).1 (T.L.cell T.me f i n).2 = T.law.cell (T.src (T.lastOpenedClass f i, [])) ty)
    (nK : 2 ^ expFormat c * Fintype.card T.Ty ≤ T.p.nK) :
    (Ledger.mk T (N.names ty₀ (e ·))).Named := by
  have mod (x ty) : (N.kind x * Fintype.card T.Ty + e ty) % Fintype.card T.Ty = e ty := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (e ty).2]
  -- Valid objects are rough, so the maps are injective on them.
  refine ⟨fun ν hν ν' hν' eq => ?_, fun i β hi hβ => ?_,
    fun _ hx _ hy => h.step ⟨hx.1.rough hc, hx.2⟩ ⟨hy.1.rough hc, hy.2⟩, fun _ => List.length_ofFn, ?_,
    h.pay.mono ?_, h.pay_lt, ?_, fun x ty => ?_,
    fun x ty _ => cell _ _ _ _ (mod ..), fun x hx => h.tgt.mono fun _ hy => hy.rough (hx.pass.trans (Nat.le_succ _)),
    fun x hx => (h.top _ hx.pass).mono fun _ hy => Ledger.IsTg.rough hy (hx.pass.trans (Nat.le_succ _)),
    fun x hx => (h.out _ hx.pass).mono fun _ hy => Ledger.IsTg.rough hy (hx.pass.trans (Nat.le_succ _))⟩
  -- Merging leaves the named vertices alone, and gives the two trees of an item the same names.
  · exact h.node (hν.rough hc) (hν'.rough hc) (by simpa only [names, hν.merge, hν'.merge] using eq)
  · simp [names, Item.root, Node.merge, hi, hβ]
  · rintro _ d ⟨hd, rfl⟩ d' ⟨hd', same⟩ eq
    refine h.word _ hd.head.use.pass (hd.rough hc) (same ▸ hd'.rough hc) (List.ofFn_injective ?_)
    exact eq.trans (congrArg (fun i => List.ofFn (N.word i d')) (congrArg Use.pass same))
  · rintro π ⟨_, _, _, hi, _, hπ⟩
    exact hπ.rough hi
  -- The kind of a noise product determines its type as the remainder, and its format as the quotient.
  · rintro f i hi ⟨x, ty⟩ hx ⟨x', ty'⟩ hx' eq
    obtain rfl : ty = ty' := e.injective (Fin.ext ((mod x ty).symm.trans ((congrArg (· % _) eq).trans (mod x' ty'))))
    exact congrArg (·, ty) (h.kind.1 (hx.rough hc hi) (hx'.rough hc hi)
      (Nat.eq_of_mul_eq_mul_right (e ty).pos (Nat.add_right_cancel eq)))
  · exact (Nat.add_lt_add_left (e ty).2 _).trans_le
      (((Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ (h.kind.2 x))).trans nK)

end Numbering

namespace Setting.Small

variable {T : Setting} {k u a b c : ℕ} (h : T.Small k u a b c) (p₀ : Sel T → ℕ)
include h

/-- Half of the indices of cofactors are enough for the juntas, or for the pairs of wires. -/
theorem le_half_indices (le : (2 ^ u) ^ expUnknown c ≤ T.A.nLeg) : (2 ^ u) ^ (5 * unit c) ≤ T.A.nLeg / 2 := by
  have := h.le
  have := h.le_unit
  exact (Nat.le_div_iff_mul_le two_pos).2 <| (Nat.mul_le_mul_left _ h.two_le).trans <| le.trans' <|
    pow_succ (2 ^ u) _ ▸ Nat.pow_le_pow_right (Nat.two_pow_pos u) (by unfold expUnknown; omega)

theorem allJuntas : CardLe (2 ^ u) {s : Sel T // RoughJunta s} (5 * unit c) :=
  h.roughJuntas.mono (by have := h.le_unit; omega)

omit h in
/-- The strings of pass `n` are long enough to name its unknown terms. -/
theorem le_card_words {n : ℕ} (long : expDebt c a b n * u ≤ T.m n) :
    (2 ^ u) ^ expDebt c a b n ≤ Nat.card (Fin (T.m n) → Bool) := by
  rw [← pow_mul, mul_comm]
  simpa using Nat.pow_le_pow_right two_pos long

/-- The strings of all passes together. -/
theorem allWords : CardLe (2 ^ u) {x : List Bool // ∃ i ≤ T.R, x.length ≤ T.m i} (1 + 2 * expDebt c a b T.R) :=
  h.passes.ex' fun i hi => (h.words hi).mono <| Nat.mul_le_mul_left _ <| Nat.add_le_add_left (Nat.mul_le_mul_right _
    (by have := expRoot_mono (c := c) (by have := h.le; omega) a b hi; omega)) _

/-- The common exponent covers a root, a string, a bin and an index of a sharing at once. -/
private theorem le_expAll :
    1 + 4 * c + 7 * unit c + 2 * expDebt c a b T.R + expRoot c a b (T.R + 1) ≤ expAll c a b T.R := by
  have := h.le
  have := h.le_unit
  have := add_le_expTermOver (c := c) (by omega) (expRoot c a b T.R)
  have : expAll c a b T.R = expRoot c a b (T.R + 1) + 8 * expTermOver c (expRoot c a b T.R) := two_mul _
  unfold expDebt
  omega

/-- The vertices that need names. -/
theorem allVertices : CardLe (2 ^ u) {ν // RoughVertex (RoughBefore c p₀ (T.R + 1)) ν} (expAll c a b T.R) :=
  (h.nodes (h.roots p₀ _)).mono (by have := h.le_expAll; omega)

/-- The pairs of a vertex and a string that need names. -/
theorem allSteps : CardLe (2 ^ u)
    {x : Node T × List Bool // RoughVertex (RoughBefore c p₀ (T.R + 1)) x.1 ∧ ∃ i ≤ T.R, x.2.length ≤ T.m i}
    (expAll c a b T.R) :=
  (((h.nodes (h.roots p₀ _)).prod h.allWords).of_range (fun x => (x.1.1, x.2.1))
    fun _ hx => ⟨(⟨_, hx.1⟩, ⟨_, hx.2⟩), rfl⟩).mono (by have := h.le_expAll; omega)

theorem allBins : CardLe (2 ^ u) {y // RoughBin p₀ y} (expAll c a b T.R) :=
  (h.targets p₀).mono (by have := h.le_expAll; omega)

/-- The pairs of a bin and an index of a sharing. -/
theorem overBins {α : Type} (hα : CardLe (2 ^ u) α (4 * c)) :
    CardLe (2 ^ u) {x : Tg T × α // RoughBin p₀ x.1} (expAll c a b T.R) :=
  (((h.targets p₀).prod hα).of_range (fun x => (x.1.1, x.2)) fun x hx => ⟨(⟨_, hx⟩, x.2), rfl⟩).mono
    (by have := h.le_expAll; omega)

/-- A small setting has a naming, provided that there are enough kinds of noise products, indices of cofactors, bit
strings and chunk strings. -/
theorem exists_named (ty₀ : T.Ty) (e : T.Ty ≃ Fin (Fintype.card T.Ty))
    (cell : ∀ (f : Fam T.R) (i n : ℕ) (ty : T.Ty), n % Fintype.card T.Ty = e ty →
      Lit.part true (T.L.cell T.me f i n).1 (T.L.cell T.me f i n).2 = T.law.cell (T.src (T.lastOpenedClass f i, [])) ty)
    (nK : 2 ^ expFormat c * Fintype.card T.Ty ≤ T.p.nK) (nLeg : (2 ^ u) ^ expUnknown c ≤ T.A.nLeg)
    (long : ∀ n ≤ T.R, expDebt c a b n * u ≤ T.m n) (chunks : (2 ^ u) ^ expAll c a b T.R ≤ Nat.card T.Chunks) :
    ∃ nm : Names T, (Ledger.mk T nm).Named := by
  -- Number the juntas first. This fixes the sets of the other rough objects, each of which is small enough to number.
  obtain ⟨sel, hsel⟩ := h.allJuntas.exists_injOn_lt (h.le_half_indices nLeg)
  obtain ⟨pair, hpair⟩ := (h.pairs (2 * sel ·)).exists_injOn_lt (h.le_half_indices nLeg)
  obtain ⟨kind, hkind⟩ := h.toBounded.cardLe_formats.exists_injOn_lt le_rfl
  obtain ⟨node, hnode⟩ := (h.allVertices (2 * sel ·)).exists_injOn chunks
  obtain ⟨step, hstep⟩ := (h.allSteps (2 * sel ·)).exists_injOn chunks
  obtain ⟨tgt, htgt⟩ := (h.allBins (2 * sel ·)).exists_injOn chunks
  -- The remaining maps are chosen separately for each pass.
  have passes {α β : ℕ → Type} {s : ∀ i, Set (α i)} [∀ i, Nonempty (β i)]
      (ex : ∀ i ≤ T.R, ∃ f : α i → β i, Set.InjOn f (s i)) : ∃ f : ∀ i, α i → β i, ∀ i ≤ T.R, Set.InjOn (f i) (s i) :=
    Classical.skolem (p := fun i (f : α i → β i) => i ≤ T.R → Set.InjOn f (s i)) |>.1 fun i =>
      (em (i ≤ T.R)).elim (fun hi => (ex i hi).imp fun _ hf _ => hf) fun hi => ⟨Classical.arbitrary _, (absurd · hi)⟩
  have : Nonempty T.Chunks := ⟨tgt (.win .empty, .pair fun _ => none)⟩
  obtain ⟨word, hword⟩ := passes fun n hn => (h.debts (2 * sel ·) n).exists_injOn (le_card_words (long n hn))
  obtain ⟨top, htop⟩ := passes fun i hi => (h.overBins (2 * sel ·) (h.topProds hi).mono).exists_injOn chunks
  obtain ⟨out, hout⟩ := passes fun i hi => (h.overBins (2 * sel ·) (h.outs hi)).exists_injOn chunks
  exact ⟨_, Numbering.Injective.named (N := ⟨sel, pair, kind, word, node, step, tgt, top, out⟩)
    ⟨hsel, hpair, hkind, hword, hnode, hstep, htgt, htop, hout⟩ h.toBounded ty₀ e cell nK⟩

end Setting.Small

end Pke.IndependentFactors.Shift
