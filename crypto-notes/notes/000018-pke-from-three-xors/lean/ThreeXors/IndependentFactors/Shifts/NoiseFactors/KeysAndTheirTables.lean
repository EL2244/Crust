import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesFromSeeds

/-! # Keys and their bundles

The bookkeeping for Theorem 25.18. The keys, apart from the coins of the sharing, form one family indexed by `Slot`, and
each hides a bundle of tables (`Part`). Every table of a bundle is a summand of one revealed table, whose space is the
sum of the spaces of its summands (`space_eq`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Setting
variable (T : Setting X)

/-- The indices of the keys, apart from the coins of the sharing. -/
abbrev Slot : Type := T.PRoot ⊕ T.Cell ⊕ T.Debt ⊕ T.Pair ⊕ T.share.J ⊕ T.G ⊕ T.Ln × Bool

namespace Slot
variable {T}

/-- The key of a link. -/
@[match_pattern] abbrev root (r : T.PRoot) : T.Slot := .inl r

/-- The key of a box in (G1). -/
@[match_pattern] abbrev cell (κ : T.Cell) : T.Slot := .inr (.inl κ)

/-- The key of an unknown term in (G2). -/
@[match_pattern] abbrev debt (d : T.Debt) : T.Slot := .inr (.inr (.inl d))

/-- The key of an edge name in (G3). -/
@[match_pattern] abbrev pair (v : T.Pair) : T.Slot := .inr (.inr (.inr (.inl v)))

/-- The key of a share in (G5). -/
@[match_pattern] abbrev side (j : T.share.J) : T.Slot := .inr (.inr (.inr (.inr (.inl j))))

/-- The part of H_g at unassigned helper names, which is its own key. -/
@[match_pattern] abbrev frame (g : T.G) : T.Slot := .inr (.inr (.inr (.inr (.inr (.inl g)))))

/-- The part of q_{l,e} at unassigned helper names, which is its own key. -/
@[match_pattern] abbrev lane (x : T.Ln × Bool) : T.Slot := .inr (.inr (.inr (.inr (.inr (.inr x)))))
end Slot

/-- The indices of the bundle of a key: the value and the posts of a box, the posts of an origin of a copy, and
otherwise a single table. -/
def Part : T.Slot → Type
  | .cell κ => Option (T.opening.Post κ)
  | .debt d => T.norm.Post d
  | .pair v => T.second.Post v
  | .side j => T.third.Post j
  | .root _ | .frame _ | .lane _ => Unit

noncomputable instance : ∀ t, Fintype (T.Part t)
  | .cell κ => (inferInstance : Fintype (Option (T.opening.Post κ)))
  | .debt d => T.norm.finPost d
  | .pair v => T.second.finPost v
  | .side j => T.third.finPost j
  | .root _ | .frame _ | .lane _ => (inferInstance : Fintype Unit)

/-- The summands of the revealed tables: the tables of all bundles, and the aggregates of the sharing. -/
abbrev Atom : Type := (Σ t, T.Part t) ⊕ T.share.L

/-- The space in which a table of a bundle looks uniform. -/
def partSpace : ∀ t, T.Part t → Keys.Sub X
  | .root r, _ => Bl (T.pWin r)
  | .cell κ, o => Bl (o.elim (T.cellWin κ) (T.opening.win κ))
  | .debt d, i => Bl (T.norm.win d i)
  | .pair v, i => Bl (T.second.win v i)
  | .side j, i => Bl (T.third.win j i)
  | .frame g, _ => T.H₀ g
  | .lane x, _ => T.Q₀ x.1 x.2

/-- The space in which a summand looks uniform. -/
def atomSpace : T.Atom → Keys.Sub X := Sum.elim (fun x => T.partSpace x.1 x.2) T.share.space

/-- The revealed table to which the value of a box is added: p_l, ζ_l, H_g or q_{l,e}. -/
def cellClass : T.Cell → T.Shown
  | .inl d => .inr (.inl (T.legLane d))
  | .inr (.inl c) => .inr (.inr (.inl (T.contLane c)))
  | .inr (.inr (n, _, false)) => .inr (.inr (.inr (.inl (T.nameFrame n))))
  | .inr (.inr (n, _, true)) => .inr (.inr (.inr (.inr (T.lane n, T.kind n))))

/-- The revealed table to which a table of a bundle is added. A post goes to its aggregate. -/
def partClass : ∀ t, T.Part t → T.Shown
  | .root r, _ => .inl (.inr (.inr (.inr (.inr (.inr (T.pLetter r))))))
  | .cell κ, o => o.elim (T.cellClass κ) fun i => .inl (.inl (T.opening.letter κ i))
  | .debt d, i => .inl (.inr (.inl (T.norm.letter d i)))
  | .pair v, i => .inl (.inr (.inr (.inl (T.second.letter v i))))
  | .side j, i => .inl (.inr (.inr (.inr (.inr (.inl (T.third.letter j i))))))
  | .frame g, _ => .inr (.inr (.inr (.inl g)))
  | .lane x, _ => .inr (.inr (.inr (.inr x)))

/-- The revealed table to which a summand is added. -/
def atomClass : T.Atom → T.Shown :=
  Sum.elim (fun x => T.partClass x.1 x.2) fun l => .inl (.inr (.inr (.inr (.inl l))))

/-- A sum over all summands, split by the kind of key. -/
theorem sum_atom {M : Type} [AddCommMonoid M] (f : T.Atom → M) : ∑ a, f a =
    ∑ r, f (.inl ⟨.root r, ()⟩) + (∑ κ, f (.inl ⟨.cell κ, none⟩) + ∑ κ, ∑ i, f (.inl ⟨.cell κ, some i⟩)) +
      ∑ d, ∑ i : T.norm.Post d, f (.inl ⟨.debt d, i⟩) + ∑ v, ∑ i : T.second.Post v, f (.inl ⟨.pair v, i⟩) +
      ∑ j, ∑ i : T.third.Post j, f (.inl ⟨.side j, i⟩) + ∑ g, f (.inl ⟨.frame g, ()⟩) + ∑ x, f (.inl ⟨.lane x, ()⟩) +
      ∑ l, f (.inr l) := by
  have root (r) : ∑ i, f (.inl ⟨.root r, i⟩) = _ := Fintype.sum_unique fun i : Unit => f (.inl ⟨.root r, i⟩)
  have cell (κ) : ∑ i, f (.inl ⟨.cell κ, i⟩) = _ := Fintype.sum_option fun i => f (.inl ⟨.cell κ, i⟩)
  have frame (g) : ∑ i, f (.inl ⟨.frame g, i⟩) = _ := Fintype.sum_unique fun i : Unit => f (.inl ⟨.frame g, i⟩)
  have lane (x) : ∑ i, f (.inl ⟨.lane x, i⟩) = _ := Fintype.sum_unique fun i : Unit => f (.inl ⟨.lane x, i⟩)
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← Finset.sum_add_distrib, Fintype.sum_sum_type (α₁ := T.PRoot),
    Fintype.sum_sum_type (α₁ := T.Cell), Fintype.sum_sum_type (α₁ := T.Debt), Fintype.sum_sum_type (α₁ := T.Pair),
    Fintype.sum_sum_type (α₁ := T.share.J), Fintype.sum_sum_type (α₁ := T.G)]
  simp only [root, cell, frame, lane, ← add_assoc]
  rfl

/-- A sum of spaces over all summands, split by the kind of key. -/
theorem iSup_atom (f : T.Atom → Keys.Sub X) : ⨆ a, f a =
    (⨆ r, f (.inl ⟨.root r, ()⟩)) ⊔ ((⨆ κ, f (.inl ⟨.cell κ, none⟩)) ⊔ ⨆ (κ) (i), f (.inl ⟨.cell κ, some i⟩)) ⊔
      (⨆ (d) (i : T.norm.Post d), f (.inl ⟨.debt d, i⟩)) ⊔ (⨆ (v) (i : T.second.Post v), f (.inl ⟨.pair v, i⟩)) ⊔
      (⨆ (j) (i : T.third.Post j), f (.inl ⟨.side j, i⟩)) ⊔ (⨆ g, f (.inl ⟨.frame g, ()⟩)) ⊔
      (⨆ x, f (.inl ⟨.lane x, ()⟩)) ⊔ ⨆ l, f (.inr l) := by
  have root (r) : ⨆ i, f (.inl ⟨.root r, i⟩) = _ := iSup_unique (f := fun i : Unit => f (.inl ⟨.root r, i⟩))
  have cell (κ) : ⨆ i, f (.inl ⟨.cell κ, i⟩) = _ := iSup_option fun i => f (.inl ⟨.cell κ, i⟩)
  have frame (g) : ⨆ i, f (.inl ⟨.frame g, i⟩) = _ := iSup_unique (f := fun i : Unit => f (.inl ⟨.frame g, i⟩))
  have lane (x) : ⨆ i, f (.inl ⟨.lane x, i⟩) = _ := iSup_unique (f := fun i : Unit => f (.inl ⟨.lane x, i⟩))
  rw [iSup_sum, iSup_sigma, ← iSup_sup_eq, iSup_sum (β := T.PRoot), iSup_sum (β := T.Cell), iSup_sum (β := T.Debt),
    iSup_sum (β := T.Pair), iSup_sum (β := T.share.J), iSup_sum (β := T.G)]
  simp only [root, cell, frame, lane, ← sup_assoc]
  rfl

/-- The space of a revealed table is the sum of the spaces of its summands. -/
theorem space_eq (o : T.Shown) : T.space o = ⨆ (a) (_ : T.atomClass a = o), T.atomSpace a := by
  rw [iSup_atom, iSup_sum (β := T.Leg), iSup_sum (β := T.Cont), iSup_prod]
  simp only [iSup_prod (β := T.Core), iSup_bool_eq, iSup_sup_eq]
  dsimp only [atomClass, atomSpace, partClass, partSpace, cellClass, Geo.cellWin, Sum.elim_inl, Sum.elim_inr,
    Option.elim]
  rcases o with (l | l | l | l | l | l) | l | l | g | ⟨l, e⟩ <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, iSup_false, iSup_bot, bot_sup_eq, sup_bot_eq,
      iSup_iSup_eq_left]
  iterate 8 rfl
  · simp only [space, sup_comm, iSup_comm (ι := T.Core)]
  · simp only [space, sup_comm, iSup_comm (ι := T.Core), Prod.mk.injEq]

/-- The bound on the number of tables that the reduction has to add up. -/
theorem card_atom_le : Fintype.card T.Atom ≤ T.count := by
  have := T.sum_atom fun _ => (1 : ℕ)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
  simp only [this, count, Fintype.card_sigma, Fintype.card_sum (α := T.Letter), Fintype.card_sum (α := T.Ln),
    Fintype.card_sum (α := T.G), Fintype.card_sum (α := T.opening.L), Fintype.card_sum (α := T.norm.L),
    Fintype.card_sum (α := T.second.L), Fintype.card_sum (α := T.share.L)]
  omega

/-- The bound on the number of hybrids: one for each key, and one for the sharing. -/
theorem card_slot_lt : Fintype.card T.Slot + 1 ≤ T.count := by
  simp only [count, Fintype.card_sum]
  omega

end Setting

namespace Print
variable {T : Setting X} {s : ℕ} {ε : ℝ} (m : Print T s ε)

/-- The set of values of a key. -/
def Coin : T.Slot → Type
  | .root r => m.PKey r
  | .cell κ => m.ν.Key κ
  | .debt d => m.μ₁.Key d
  | .pair v => m.μ₂.Key v
  | .side j => m.μ₃.Key j
  | .frame g => T.H₀ g
  | .lane x => T.Q₀ x.1 x.2

instance : ∀ t, Finite (m.Coin t) := by
  rintro (_ | _ | _ | _ | _ | _ | _) <;> unfold Coin <;> infer_instance

instance : ∀ t, Nonempty (m.Coin t) := by
  rintro (_ | _ | _ | _ | _ | _ | _) <;> unfold Coin <;> infer_instance

/-- The key with a given index. -/
def coin (k : m.Key) : ∀ t, m.Coin t
  | .root r => k.1 r
  | .cell κ => k.2.1 κ
  | .debt d => k.2.2.1 d
  | .pair v => k.2.2.2.1 v
  | .side j => k.2.2.2.2.2.1 j
  | .frame g => k.2.2.2.2.2.2.1 g
  | .lane x => k.2.2.2.2.2.2.2 x

/-- The keys of the noise factors, rearranged as the coins of the sharing and one family of all other keys. -/
def coins : m.Key ≃ m.η.Ω × ∀ t, m.Coin t where
  toFun k := (k.2.2.2.2.1, m.coin k)
  invFun p := (fun r => p.2 (.root r), fun κ => p.2 (.cell κ), fun d => p.2 (.debt d), fun v => p.2 (.pair v), p.1,
    fun j => p.2 (.side j), fun g => p.2 (.frame g), fun x => p.2 (.lane x))
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (funext (by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl))

end Print

end Pke.IndependentFactors.Lane
