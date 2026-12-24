import ThreeXors.IndependentFactors.Shifts.Reduction.CountingWiresAndTargets

/-! # Counting roots and unknown terms (a form of Lemma 27.18(c))

The unknown terms of a pass are built from the roots that exist when it begins, and its new roots from these unknown
terms. So in a small setting both have constant exponents, by induction on the pass (`Setting.Small.roots`). Every
setting is small for some choice of the numbers (`Setting.exists_small`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset

namespace Stair

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X}
  {F : Stair σ} {U n c : ℕ} {I I' : Type} (h : CardLe U C.Chunk 1) (hc : F.len n 0 ≤ c)
include h hc

/-- The exponent of the pieces of a share. -/
theorem cardLe_sharePieces : CardLe U (F.Cp n) c := ((F.wordMaskPiece n).cardLe h).mono (by rw [len_eq] at hc; omega)

variable (hI : CardLe U I c)
include hI

/-- The exponent of the products of the pads that mask the left factor in a sharing. -/
theorem cardLe_topProd : CardLe U (F.TopProd I) (2 * c) :=
  (hI.prod ((F.wordTreeProd _).cardLe h)).mono (by rw [len_eq] at hc; omega)

variable (hI' : CardLe U I' c)
include hI'

/-- The exponent of the tasks of a sharing. -/
private theorem cardLe_task : CardLe U (F.Task I I') (3 * c) :=
  ((hI.prod ((F.wordTreeProd _).cardLe h)).prod (hI'.prod (F.wordF2.cardLe h))).mono (by rw [len_eq] at hc; omega)

/-- The exponent of the shares of one origin. -/
theorem cardLe_sharesOfOrigin : CardLe U (F.Out n I I') (4 * c) :=
  ((cardLe_task h hc hI hI').prod ((F.wordMaskShare n).cardLe h)).mono (by rw [len_eq] at hc; omega)

/-- The exponent of the symbols of one origin. -/
theorem cardLe_symbolsOfOrigin : CardLe U (F.OriginSymbol n I I') (4 * c) :=
  ((hI.prod (((F.wordTreeMask _).cardLe h).sum (((F.treeCommon _).cardLe h).sum
    (((F.wordTreeCol _).cardLe h).prod ((F.wordTreeLeaf _).cardLe h))))).sum
      ((cardLe_task h hc hI hI').prod ((F.wordMaskSymbol n).cardLe h))).mono (by rw [len_eq] at hc; omega)

end Stair

namespace Shift

open Noise

/-- The exponent for the unknown terms exceeds that for their roots, with room for a header and a path. -/
theorem add_le_expTermOver {c : ℕ} (hc : 0 < c) (r : ℕ) : 12 * unit c + r ≤ expTermOver c r := by
  have := Nat.le_mul_of_pos_right (r + unit c + 1) hc
  unfold expTermOver
  omega

theorem expRoot_mono {c : ℕ} (hc : 0 < c) (a b : ℕ) : Monotone (expRoot c a b) :=
  monotone_nat_of_le_succ fun n => by
    have := add_le_expTermOver hc (expRoot c a b n)
    rw [expRoot]
    omega

namespace Setting.Small

variable {T : Setting} {k u a b c : ℕ} (h : T.Small k u a b c) (p₀ : Sel T → ℕ)
include h

theorem nodeSets : CardLe (2 ^ u) T.NodeSets c := (h.A.nodeSets _).mono (by have := h.size; omega)

/-- The components of the left factors of a renaming. -/
theorem rComps : CardLe (2 ^ u) (RComp T) c :=
  (h.productTypes.prod ((h.A.nodeSets _).prod (h.A.nodeSets _))).mono (by have := h.size; omega)

/-- The products of the pads in the sharing of pass `i`. -/
theorem topProds {i : ℕ} (hi : i ≤ T.R) : CardLe (2 ^ u) ((T.stair i).TopProd T.Short) (2 * c) :=
  Stair.cardLe_topProd h.A.chunks (h.stair i hi) h.cores

/-- The shares of pass `i`. -/
theorem outs {i : ℕ} (hi : i ≤ T.R) : CardLe (2 ^ u) ((T.stair i).Out T.ht T.Short T.NodeSets) (4 * c) :=
  Stair.cardLe_sharesOfOrigin h.A.chunks (h.stair i hi) h.cores h.nodeSets

/-- The symbols of the sharing of pass `i`. -/
theorem idxs {i : ℕ} (hi : i ≤ T.R) : CardLe (2 ^ u) ((T.stair i).OriginSymbol T.ht T.Short T.NodeSets) (4 * c) :=
  Stair.cardLe_symbolsOfOrigin h.A.chunks (h.stair i hi) h.cores h.nodeSets

/-- The pieces of a share of pass `i`. -/
theorem cps {i : ℕ} (hi : i ≤ T.R) : CardLe (2 ^ u) ((T.stair i).Cp T.ht) c :=
  Stair.cardLe_sharePieces h.A.chunks (h.stair i hi)

/-- The base roots, where the induction starts. -/
theorem baseRoots : CardLe (2 ^ u) {r // RoughBase c p₀ r} (expRoot c a b 0) := by
  have idx := h.A.indices h.nLegA h.nHA
  have tg := h.productTypes.prod (h.targets p₀)
  have inner := (h.A.allNodes.subtype fun ν => T.σ.depth ν < T.σ.mid).prod (h.of_card h.J)
  have lanes := (h.B.helperIndices h.nLegB h.nHB).prod (h.bits.option.prod (inner.prod inner))
  -- Count a sum of eight sets of tuples, one for each kind of base root.
  refine (((h.A.lanes.prod ((h.A.const (α := Noise.Sym)).prod idx)).sum ((h.A.frames.prod idx).sum
    ((h.A.tracks.prod (h.A.frames.prod idx)).sum (idx.sum (lanes.sum
    (((h.A.names h.nLegA).prod (h.A.bool.prod (h.cores.prod h.bits))).sum
    ((h.uses.sigma fun x => tg.prod (h.idxs x.2.pass)).sum
      (h.uses.sigma fun x => tg.prod ((h.outs x.2.pass).prod (h.cps x.2.pass)))))))))).of_range
    (Sum.elim (fun x => .cell (x.1.1, x.1.2) x.2.1 x.2.2) <| Sum.elim (fun x => .real x.1 x.2) <|
      Sum.elim (fun x => .copy x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .shift x) <|
      Sum.elim (fun x => .lane x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .rek x.1 x.2.1 x.2.2.1 x.2.2.2) <|
      Sum.elim (fun x => .shr x.1 x.2.1.1 x.2.1.2 x.2.2) fun x => .cp x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) ?_).mono
    (by have := h.le; have := h.le_unit; have := h.Q; unfold expRoot; omega)
  -- Every rough base root comes from one of these tuples.
  rintro (⟨l, V, o⟩ | ⟨g, o⟩ | ⟨f, g, o⟩ | o | ⟨v, β, lam⟩ | ⟨y, z, K, e⟩ | _ | _ | ⟨x, ty, y, i⟩ |
    ⟨x, ty, y, j, i⟩) hr
  exacts [⟨.inl ((⟨_, hr.1⟩, l.2), V, ⟨o, hr.2⟩), rfl⟩, ⟨.inr (.inl (g, ⟨o, hr⟩)), rfl⟩,
    ⟨.inr (.inr (.inl (f, g, ⟨o, hr⟩))), rfl⟩, ⟨.inr (.inr (.inr (.inl ⟨o, hr⟩))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inl (⟨v, hr⟩, β, lam))))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inr (.inl (⟨y, hr.1⟩, z, ⟨K, hr.2⟩, e)))))), rfl⟩, hr.elim, hr.elim,
    ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨x, hr.1⟩, (ty, ⟨y, hr.2⟩), i⟩)))))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨x, hr.1⟩, (ty, ⟨y, hr.2⟩), j, i⟩)))))), rfl⟩]

/-- The strings along which pass `n` renames vertices. -/
theorem words {n : ℕ} (hn : n ≤ T.R) : CardLe (2 ^ u) {x : List Bool // x.length ≤ T.m n} (2 * expDebt c a b n) :=
  ((CardLe.bool le_rfl).lists' _).two_pow h.pos (by have := h.word n hn; rw [mul_assoc]; omega)

section

variable {G : Root T → Prop} {r : ℕ} (hG : CardLe (2 ^ u) {x // G x} r)
include hG

/-- The vertices below a set of roots of exponent `r`. -/
theorem nodes : CardLe (2 ^ u) {ν // RoughVertex G ν} (r + unit c) :=
  (hG.prod h.paths).of_range (fun x => (x.1.1, x.2.1)) fun _ hν => ⟨(⟨_, hν.1⟩, ⟨_, hν.2⟩), rfl⟩

/-- The unknown terms over a set of roots of exponent `r`. -/
theorem unknownTermsIn : CardLe (2 ^ u) {d // RoughTermIn c p₀ G d} (expTermOver c r) :=
  (((h.heads p₀).prod ((h.nodes hG).shortLists c)).of_range (fun x => (x.1.1, x.2.1))
    fun _ hd => ⟨(⟨_, hd.head⟩, ⟨_, hd.node⟩), rfl⟩).mono (by unfold expTermOver; omega)

end

/-- The roots that one pass adds. -/
theorem newRoots {G : Root T → Prop} {n : ℕ} (hG : CardLe (2 ^ u) {x // G x} (expRoot c a b n)) :
    CardLe (2 ^ u) {x // RoughNew c p₀ G n x} (4 * expDebt c a b n) := by
  have := h.le
  have := h.le_unit
  have := add_le_expTermOver (c := c) (by omega) (expRoot c a b n)
  have : (unit c + c + 1) * c ≤ (expRoot c a b n + unit c + 1) * c := by
    have := expRoot_mono (c := c) (by omega) a b n.zero_le
    exact Nat.mul_le_mul_right _ (by rw [expRoot] at this; omega)
  have comps : CardLe (2 ^ u) {x : T.LitSet × RComp T // #x.1 ≤ c} (unit c + c) :=
    (h.terms.prod h.rComps).of_range (fun x => (x.1.1, x.2)) fun x hx => ⟨(⟨_, hx⟩, x.2), rfl⟩
  have steps (x : {x : Use T // RoughBatch c x ∧ x.pass = n}) :
      CardLe (2 ^ u) (Step (T.m x.1.pass)) (2 * expDebt c a b n + 1) :=
    ((h.words (x.2.2 ▸ x.2.1.pass)).of_imp fun _ e => x.2.2 ▸ e.le).prod h.A.bool
  -- Count the tuples that describe a root of a renaming or of a normal form.
  refine (((((h.uses.of_imp fun _ => And.left).sigma steps).prod
    ((CardLe.lt h.two_le (h.le_pow.trans_eq (pow_one _).symm)).prod
       ((h.nodes hG).prod (h.productTypes.prod h.rComps)))).sum
    ((h.unknownTermsIn p₀ hG).prod
       ((h.productTypes.option.lists' c).prod (h.roughCarriers.prod (comps.shortLists c))))).of_range
    (Sum.elim (fun x => .ren x.1.1 x.2.1 x.2.2.1.1.1 x.2.2.1.1.2 x.1.2 x.2.2.2.1 x.2.2.2.2)
      fun x => .nrm x.1.1.1 x.1.1.2 x.2.1 x.2.2.1 x.2.2.2) ?_).mono (by unfold expDebt expTermOver at *; omega)
  -- Every new root comes from one of them.
  rintro (_ | _ | _ | _ | _ | _ | ⟨x, j, ρ, β, st, ty, e⟩ | ⟨d, N, τ, Y, e⟩ | _ | _) hr <;> try exact hr.elim
  exacts [⟨.inl (⟨⟨x, hr.1, hr.2.1⟩, st⟩, ⟨j, hr.2.2.1⟩, ⟨_, hr.2.2.2⟩, ty, e), rfl⟩,
    ⟨.inr (⟨_, hr.1⟩, ⟨τ, hr.2.1⟩, ⟨Y, hr.2.2.1⟩, ⟨e, hr.2.2.2⟩), rfl⟩]

/-- The roots that might exist when pass `n` begins. -/
theorem roots (n : ℕ) : CardLe (2 ^ u) {r // RoughBefore c p₀ n r} (expRoot c a b n) := by
  induction n with
  | zero => exact h.baseRoots p₀
  | succ n ih =>
    have := h.le
    have := h.le_unit
    have := add_le_expTermOver (c := c) (by omega) (expRoot c a b n)
    exact (ih.or (h.newRoots p₀ ih)).mono (by rw [expRoot, expDebt]; omega)

/-- The unknown terms of pass `n`. -/
theorem debts (n : ℕ) : CardLe (2 ^ u) {d // RoughTermIn c p₀ (RoughBefore c p₀ n) d} (expDebt c a b n) :=
  h.unknownTermsIn p₀ (h.roots p₀ n)

end Setting.Small

/-- Every setting is small for large enough numbers. This is how the index sets are shown to be finite. -/
theorem Setting.exists_small (T : Setting) (c₀ : ℕ) : ∃ u a c, c₀ ≤ c ∧ T.Small 1 u a a c := by
  -- Take c above all the constants.
  have bd (f : ℕ → ℕ) : ∃ c, ∀ i ≤ T.R, f i ≤ c :=
    ⟨(range (T.R + 1)).sup f, fun i hi => le_sup (mem_range_succ_iff.2 hi)⟩
  obtain ⟨c₁, h₁⟩ := bd fun i => T.sN i + T.wB i + (univ.sup fun h => T.expGrid 1 (T.wD h i)) + (T.stair i).len T.ht 0
  obtain ⟨c, hc⟩ : ∃ c, c₀ + c₁ + T.w.Q 1 + T.t + (4 * T.law.size + 6) + Fintype.card T.Ty + Fintype.card T.Cmp ≤ c :=
    ⟨_, le_rfl⟩
  have bounded : T.Bounded 1 c :=
    ⟨by omega, by omega, fun i hi => by have := h₁ i hi; omega, fun i hi => by have := h₁ i hi; omega,
      fun h i hi => (le_sup (f := fun h => T.expGrid 1 (T.wD h i)) (mem_univ h)).trans (by have := h₁ i hi; omega),
      by omega, by omega, fun i hi => by have := h₁ i hi; omega⟩
  -- Take u above the sizes of all other sets.
  obtain ⟨m, hm⟩ := bd T.m
  have := Nat.two_pow_pos c
  have key {n u : ℕ} (h : n ≤ u) : n < 2 ^ u := h.trans_lt Nat.lt_two_pow_self
  obtain ⟨u, hu⟩ : ∃ u, Fintype.card T.C.Area + Fintype.card T.C.Cell + Fintype.card T.C.Region +
      Fintype.card T.C.Chunk + Fintype.card T.C.Part + Fintype.card T.C.Plain + Nat.card T.Nd + 3249 * (T.w.p.R + 1) +
      2 * planeBound T.w.p T.A.L₀ T.w.L.nI + 2 * planeBound T.w.p T.B.L₀ T.w.L.nI + T.L₀ + T.L.nI + 2 ^ c +
      expFormat c + Fintype.card T.V + Fintype.card T.W₀ + Fintype.card T.W₁ + Fintype.card T.J +
      Fintype.card T.Pb + T.π + m ≤ u := ⟨_, le_rfl⟩
  have world (L₀) (h : 2 * planeBound T.w.p L₀ T.w.L.nI ≤ u) : T.w.Small L₀ 1 u := by
    refine ⟨⟨(key ?_).le, key ?_, (key ?_).le, (key ?_).le, (key ?_).le, (key ?_).le⟩, (key ?_).le, (key ?_).le,
      (key h).le⟩ <;> omega
  have A := world T.A.L₀ (by omega)
  -- Take a above the numbers of indices of cofactors and of helper names.
  have pow {n a : ℕ} (e : n ≤ a) : n ≤ (2 ^ u) ^ a := e.trans (Nat.lt_pow_self A.two_le).le
  refine ⟨u, T.A.nLeg + T.B.nLeg + T.A.nH false + T.A.nH true + T.B.nH false + T.B.nH true, c, by omega, bounded, A,
    world _ (by omega), key (by omega), (key (by omega)).le, by omega, by omega, (key (by omega)).le,
    (key (by omega)).le, (key (by omega)).le, (key (by omega)).le, (key (by omega)).le, (key (by omega)).le,
    pow (by omega), pow (by omega), pow (by omega),
    fun e => pow (by cases e <;> omega), fun e => pow (by cases e <;> omega), fun n hn =>
      ((hm n hn).trans (by omega)).trans (Nat.le_mul_of_pos_left u ?_)⟩
  have := bounded.le
  exact lt_of_lt_of_le (by unfold unit; positivity) (add_le_expTermOver (by omega) _)

end Shift

end Pke.IndependentFactors
