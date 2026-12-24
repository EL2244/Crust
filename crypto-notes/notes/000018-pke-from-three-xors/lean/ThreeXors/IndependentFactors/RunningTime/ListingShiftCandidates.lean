import ThreeXors.IndependentFactors.RunningTime.ComputingShiftSettings

/-! # Listing the raw objects

Which objects of the reduction are valid depends on their names, so the names must be given to a larger set that is
defined without them. The paper takes the raw objects of Definitions 26.14 to 26.17, and the formal proof takes the
*rough* objects of `Reduction/RoughValidity`. This file lists them in polynomial time. Each is a tuple of bounded length
over sets that were listed before it, and the roots are listed by induction on the pass
(`USetting.few_roughBefore_of_ptime`).

The constant `c` bounds all lengths, and `p₀` numbers the juntas. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Shift.Setting Unif

namespace USized

variable {α : Type} {e : α → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {w : ∀ a, World (Nd a) (C a) (X a)} {G : ∀ a, Sized (w a)} (h : USized e G)
include h

/-- The carriers of all noise products together can be listed. -/
theorem fewContAll : UFew e fun a x => ∃ π, (G a).IsCarrier π x := by
  have := h.world.palette
  have := h.world.consts
  have planes : UFew e fun a (π : Plane (w a).p) =>
      ∃ f g, ∃ i, i ≤ (w a).p.R + 1 ∧ ∃ n, n ≤ (w a).L.nI ∧ π = ⟨f, 0, i, g, 0, n⟩ := by ptime
  refine (planes.ex (h.world.weaken.few_carriers h.datum.weaken .var)).congr fun a x => ⟨?_, fun ⟨π, _, v⟩ => ⟨π, v⟩⟩
  rintro ⟨π, v⟩
  cases x
  · exact ⟨_, ⟨π.chain, π.slot, 0, Nat.zero_le _, 0, Nat.zero_le _, rfl⟩, Nat.zero_le _, v.2⟩
  · exact ⟨_, ⟨π.chain, π.slot, π.pass, v.1.le, _, le_rfl, rfl⟩, v.1, fun h => absurd h (lt_irrefl _)⟩

/-- The window indices of all spaces of a noise design can be listed. -/
theorem fewIdxAll : UFew e fun a o => ∃ s, (G a).IsIdx s o := by
  have := h.few_noiseProducts
  have spaces : UFew e fun a (s : Spc (w a).p) => s = .S ∨ s = .P ∨ (∃ g, s = .H g ∨ s = .M g) ∨
      (∃ g b, s = .B (⟨.inp, 0, 0, g, 0, 0⟩, b)) ∨ ∃ π : Plane (w a).p, π.Valid (G a).L₀ (w a).L.nI ∧
        ∃ b, s = .L (π, b) ∨ s = .C (π, b) ∨ ∃ z, s = .Q (π, b) z := by ptime
  refine (spaces.ex ((h.pull _ ptree_ext).fewIdx .var)).congr fun a o => ⟨?_, fun ⟨s, _, v⟩ => ⟨s, v⟩⟩
  rintro ⟨s, v⟩
  cases s <;> cases o <;> try exact v.elim
  case B.base l _ => exact ⟨_, .inr (.inr (.inr (.inl ⟨l.1.slot, l.2, rfl⟩))), v⟩
  case L.leg => exact ⟨_, by obtain ⟨v, rfl⟩ := v; simpa [Leg.lane] using v.name.plane, v⟩
  case C.cont => exact ⟨_, by obtain ⟨v, rfl⟩ := v; simpa [LCont.lane, Leg.lane] using v.leg.name.plane, v⟩
  case Q.helper =>
    exact ⟨_, by obtain ⟨-, v, rfl, -⟩ := v; simpa [HName.lane, LCont.lane, Leg.lane] using v.cont.leg.name.plane, v⟩
  all_goals exact ⟨_, by simp, v⟩

end USized

namespace USetting

variable {α : Type} {e : α → Unif.Tree} {T : α → Setting} [∀ a, (T a).IsCoded] (h : USetting e T) (c : ℕ)
  {p₀ : ∀ a, Sel (T a) → ℕ} (hp : PTime (ext e fun a => Sel (T a)) fun q => p₀ q.1 q.2) {n : α → ℕ}
include h

theorem few_roughJunta : UFew e fun a (s : Sel (T a)) => RoughJunta s :=
  h.fewJuntas h.t (h.low (fun p => 2 ^ (p.R + 3)) fun _ => le_rfl)
theorem few_roughCarrier : UFew e fun a (Y : (T a).Carriers) => RoughCarrier Y := h.A.sized.fewContAll
theorem few_paths_le_depth : UFew e fun a (β : (T a).Path) => β.length ≤ (T a).depth :=
  h.fewPaths h.depth (h.low (2 * ·.R + 1) fun _ => le_rfl)
theorem few_terms_card_le : UFew e fun a (t : (T a).LitSet) => #t ≤ c :=
  ((UFew.univ h.lits).finsets_const c).congr (by simp)
theorem few_cores : UFew e fun a (t : (T a).LitSet) => #t ≤ (T a).p.nC := .of_listed h.shorts
theorem few_roughClass : UFew e fun a (x : (T a).Cl) => RoughClass x :=
  let ⟨k, le⟩ := h.world.consts.exists_le (2 * ·.R + 1)
  h.fewRootClasses.prod (S := fun a (β : List (Role (T a).Ty)) => β.length ≤ (T a).depth) <|
    ((UFew.univ (by ptime)).lists_const k).of_imp (by ptime) fun a _ hβ => ⟨hβ.trans (le a), fun _ _ => trivial⟩
theorem few_roughFormat : UFew e fun a (k : BatchFormat (T a)) => RoughFormat c k := by
  have key {p : α → Consts} (hp : UConsts e p) : UFew e fun a (f : (p a).Ix → ℕ) => ∀ q, f q ≤ (p a).R := by
    obtain ⟨p, rfl⟩ := hp
    exact .piConst fun _ => .le (.const _)
  have deps := key h.consts
  have lists := h.few_roughClass.lists_const c
  have sets := h.few_roughClass.multisets_const c
  exact UFew.congr (P := fun a (k : BatchFormat (T a)) => ∃ f : (T a).p.Ix → ℕ, (∀ q, f q ≤ (T a).R) ∧
    ∃ f' : (T a).p.Ix → ℕ, (∀ q, f' q ≤ (T a).R) ∧ ∃ g, g < c ∧
      ∃ M : Multiset (T a).Cl, (M.card ≤ c ∧ ∀ x ∈ M, RoughClass x) ∧
      ∃ N : List (T a).Cl, (N.length ≤ c ∧ ∀ x ∈ N, RoughClass x) ∧ k = ⟨f, f', g, M, N⟩)
    (deps.ex (deps.weaken.ex (.ex (.lt (.const c)) (sets.weaken.weaken.weaken.ex
      (lists.weaken.weaken.weaken.weaken.image (by ptime)))))) fun _ _ =>
    ⟨fun v => ⟨_, fun q => (v.dep q).1, _, fun q => (v.dep q).2, _, v.grade, _, v.TM, _, v.TN, rfl⟩,
      fun ⟨_, v, _, v', _, g, _, M, _, N, eq⟩ => eq ▸ ⟨fun q => ⟨v q, v' q⟩, g, M, N⟩⟩
theorem few_roughBatch : UFew e fun a (u : Use (T a)) => RoughBatch c u :=
  have := h.few_roughFormat c
  UFew.congr (P := fun a (u : Use (T a)) => ∃ k, RoughFormat c k ∧ ∃ f g, ∃ l, l ≤ (T a).L₀ ∧ ∃ i, i ≤ (T a).R ∧
    ∃ n, n < (T a).L.nI ∧ u = ⟨f, l, i, g, n, k⟩) (by ptime) fun _ _ =>
    ⟨fun v => ⟨_, v.kind, _, _, _, v.level, _, v.pass, _, v.id, rfl⟩,
      fun ⟨_, k, _, _, _, l, _, i, _, n, eq⟩ => eq ▸ ⟨l, i, n, k⟩⟩

/-- The vertices under a listed set `G` of roots can be listed. -/
theorem few_roughVertex {G : ∀ a, Root (T a) → Prop} (hG : UFew e G) : UFew e fun a => RoughVertex (G a) :=
  hG.prod h.few_paths_le_depth

include hp

theorem few_roughItem : UFew e fun a => RoughItem (p₀ a) :=
  have := h.A.sized.few_noiseProducts
  have := h.few_roughCarrier
  have := h.few_cores
  have := h.few_roughJunta
  UFew.congr (P := fun a (i : Shift.Item (T a)) => ∃ π : Plane (T a).p, π.Valid (T a).A.L₀ (T a).w.L.nI ∧
    ∃ x, RoughCarrier x ∧ ∃ K : (T a).LitSet, #K ≤ (T a).p.nC ∧ ∃ s, RoughJunta s ∧
    ∃ z, i = ⟨⟨π, x, p₀ a s⟩, z, K, s⟩) (by ptime)
    fun _ ⟨⟨_, _, _⟩, _, _, _⟩ => ⟨fun v => ⟨_, v.plane, _, v.car, _, v.core, _, v.sel, _, by rw [← v.index]⟩,
      fun ⟨_, π, _, x, _, K, _, s, _, eq⟩ => eq ▸ ⟨π, x, K, s, rfl⟩⟩
theorem few_roughLeaf : UFew e fun a => RoughLeaf (p₀ a) :=
  (((h.few_roughItem hp).prod h.few_paths_le_depth).image (f := fun _ x => .tree x.1 x.2) (by ptime)).congr
    fun _ l => by cases l <;> simp [RoughLeaf, and_assoc]
theorem few_roughWire : UFew e fun a => RoughWire (p₀ a) := by
  have := h.few_roughItem hp
  have := h.few_paths_le_depth
  have := h.few_roughLeaf hp
  have := h.slotWires
  have vecs : Unif.Listed e fun a => Fin (T a).t → F2 := by
    have key {p : α → Consts} (hp : UConsts e p) : Unif.Listed e fun a => Fin (2 ^ ((p a).R + 3)) → F2 := by
      obtain ⟨p, rfl⟩ := hp
      exact .const _
    exact key h.consts
  refine UFew.congr (P := fun a (g : Wire (T a)) =>
    (∃ i, RoughItem (p₀ a) i ∧ ∃ β : (T a).Path, β.length ≤ (T a).depth ∧ g = .node i β) ∨
    ∃ l, RoughLeaf (p₀ a) l ∧ (g = .leaf l ∨ ∃ k, k ≤ (T a).L₀ ∧ ∃ b w, g = .slot l b k w)) (by ptime) fun _ g => ?_
  cases g <;> simp [RoughWire]
theorem few_roughPair : UFew e fun a => RoughPair (p₀ a) := .piConst fun _ => (h.few_roughWire hp).option
theorem few_roughUnknown : UFew e fun a => RoughUnknown (p₀ a) :=
  (((h.few_roughPair hp).image (f := fun _ => .pair) (by ptime)).or
    (h.few_roughJunta.image (f := fun _ => .sel) (by ptime))).congr
    fun _ π => by cases π <;> simp [RoughUnknown]
theorem few_roughBin : UFew e fun a => RoughBin (p₀ a) := h.few_roughCarrier.prod (h.few_roughUnknown hp)
theorem few_roughHeader : UFew e fun a => RoughHeader c (p₀ a) := by
  have := h.few_roughBin hp
  have := h.few_terms_card_le c
  have grids : UFew (sub (ext e fun a => Use (T a)) fun q => RoughBatch c q.2) fun q =>
      (T q.1.1).L.Valid (T q.1.1).me ((T q.1.1).wD q.1.2.chain q.1.2.pass) :=
    have h' := h.weaken.restrict (P := fun q : Σ a, Use (T a) => RoughBatch c q.2)
    let ⟨wD, _, le⟩ := h'.wD (Use.ptime_chain PTime.var.restrict) (Use.ptime_pass PTime.var.restrict)
      fun q => q.2.pass.trans (Nat.le_succ _)
    h'.palette.few_grids_of_width h'.me wD le
  exact UFew.congr (P := fun a (d : Head (T a)) => ∃ u, RoughBatch c u ∧
    ∃ x, (T a).L.Valid (T a).me ((T a).wD u.chain u.pass) x ∧ ∃ y, RoughBin (p₀ a) y ∧ ∃ be : (T a).LitSet, #be ≤ c ∧
      ∃ mu : (T a).LitSet, #mu ≤ c ∧ d = ⟨u, y.2, y.1, x, be, mu⟩)
      ((h.few_roughBatch c).ex' (grids.ex (by ptime))) fun _ _ =>
    ⟨fun v => ⟨_, v.use, _, v.ka, _, v.tg, _, v.be, _, v.mu, rfl⟩,
      fun ⟨_, u, _, x, _, y, _, be, _, mu, eq⟩ => eq ▸ ⟨u, y, x, be, mu⟩⟩

/-- The rough base roots can be listed. -/
theorem few_roughBase : UFew e fun a => RoughBase c (p₀ a) := by
  have := h.A.sized.few_noiseProducts
  have := h.A.sized.fewIdxAll
  have := h.A.sized.few_productNames
  have := h.B.sized.fewHCell
  have := h.cores
  have := h.few_cores
  have := h.few_roughBatch c
  have := h.few_roughBin hp
  have := (h.weaken (ι := fun a => Use (T a))).idxs (Use.ptime_pass .var)
  have := (h.weaken (ι := fun a => Use (T a))).outs (Use.ptime_pass .var)
  have := (h.weaken (ι := fun a => Use (T a))).cps (Use.ptime_pass .var)
  refine UFew.congr (P := fun a (r : Root (T a)) =>
    (∃ o, (∃ s, (T a).A.IsIdx s o) ∧ (r = .shift o ∨ (∃ g, r = .real g o ∨ ∃ f, r = .copy f g o) ∨
      ∃ π : Plane (T a).p, π.Valid (T a).A.L₀ (T a).w.L.nI ∧ ∃ z V, r = .cell (π, z) V o)) ∨
    (∃ v, (T a).B.IsHelperIndex v ∧ ∃ β lam, r = .lane v β lam) ∨
    (∃ y, (T a).A.IsName y ∧ ∃ K : (T a).LitSet, #K ≤ (T a).p.nC ∧ ∃ z s, r = .rek y z K s) ∨
    ∃ u, RoughBatch c u ∧ ∃ y, RoughBin (p₀ a) y ∧ ∃ ty, (∃ i : (T a).SIdx u.pass, r = .shr u ty y i) ∨
      ∃ (j : (T a).PassShare u.pass) (i : (T a).PassPiece u.pass), r = .cp u ty y j i)
    (by ptime) fun _ r => ⟨fun v => ?_, ?_⟩
  · cases r <;> try exact v.elim
    exacts [.inl ⟨_, v.2, .inr (.inr ⟨_, v.1, _, _, rfl⟩)⟩, .inl ⟨_, v, .inr (.inl ⟨_, .inl rfl⟩)⟩,
      .inl ⟨_, v, .inr (.inl ⟨_, .inr ⟨_, rfl⟩⟩)⟩, .inl ⟨_, v, .inl rfl⟩, .inr (.inl ⟨_, v, _, _, rfl⟩),
      .inr (.inr (.inl ⟨_, v.1, _, v.2, _, _, rfl⟩)), .inr (.inr (.inr ⟨_, v.1, _, v.2, _, .inl ⟨_, rfl⟩⟩)),
      .inr (.inr (.inr ⟨_, v.1, _, v.2, _, .inr ⟨_, _, rfl⟩⟩))]
  · rintro (⟨_, v, rfl | ⟨_, rfl | ⟨_, rfl⟩⟩ | ⟨_, v', _, _, rfl⟩⟩ | ⟨_, v, _, _, rfl⟩ | ⟨_, v, _, v', _, _, rfl⟩ |
      ⟨_, v, _, v', _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩)
    exacts [v, v, v, ⟨v', v⟩, v, ⟨v, v'⟩, ⟨v, v'⟩, ⟨v, v'⟩]

/-- The rough unknown terms whose open vertices lie under a listed set `G` of roots can be listed. -/
theorem few_roughTermIn {G : ∀ a, Root (T a) → Prop} (hG : UFew e G) : UFew e fun a => RoughTermIn c (p₀ a) (G a) :=
  ((h.few_roughHeader c hp).prod ((h.few_roughVertex hG).lists_const c)).congr
    fun _ _ => ⟨fun v => ⟨v.1, v.2⟩, fun v => ⟨v.1, v.2⟩⟩

/-- So can the roots that the renamings and normal forms of a pass add for these terms. -/
theorem few_roughNew {G : ∀ a, Root (T a) → Prop} (hG : UFew e G) (hn : PTime e n) :
    UFew e fun a => RoughNew c (p₀ a) (G a) (n a) := by
  have := h.few_roughBatch c
  have := h.few_roughVertex hG
  have := h.few_roughTermIn c hp hG
  have := h.few_roughCarrier
  have := h.rComps
  have := (h.weaken (ι := fun a => Use (T a))).steps (Use.ptime_pass .var)
  have : UFew e fun a (τ : List (Option (T a).Ty)) => τ.length ≤ c :=
    ((UFew.univ h.types.option).lists_const c).congr (by simp)
  have : UFew e fun a (k : List ((T a).LitSet × RComp (T a))) => k.length ≤ c ∧ ∀ x ∈ k, #x.1 ≤ c :=
    (((h.few_terms_card_le c).prod (.univ h.rComps)).lists_const c).congr (by simp)
  refine UFew.congr (P := fun a (r : Root (T a)) =>
    (∃ u, RoughBatch c u ∧ u.pass = n a ∧ ∃ j, j < c ∧ ∃ ν, RoughVertex (G a) ν ∧
      ∃ st ty k, r = .ren u j ν.1 ν.2 st ty k) ∨
    ∃ d, RoughTermIn c (p₀ a) (G a) d ∧ ∃ τ : List (Option (T a).Ty), τ.length ≤ c ∧ ∃ Y, RoughCarrier Y ∧
      ∃ k : List ((T a).LitSet × RComp (T a)), (k.length ≤ c ∧ ∀ x ∈ k, #x.1 ≤ c) ∧ r = .nrm d.1 d.2 τ Y k)
    (by ptime) fun _ r => ⟨fun v => ?_, ?_⟩
  · cases r <;> try exact v.elim
    exacts [.inl ⟨_, v.1, v.2.1, _, v.2.2.1, _, v.2.2.2, _, _, _, rfl⟩,
      .inr ⟨_, v.1, _, v.2.1, _, v.2.2.1, _, v.2.2.2, rfl⟩]
  · rintro (⟨_, u, i, _, j, _, ν, _, _, _, rfl⟩ | ⟨_, d, _, τ, _, Y, _, k, rfl⟩)
    exacts [⟨u, i, j, ν⟩, ⟨d, τ, Y, k⟩]

/-- The rough roots that exist before a fixed pass `k` can be listed, by induction on `k`. -/
theorem few_roughBefore (k : ℕ) : UFew e fun a => RoughBefore c (p₀ a) k := by
  induction k with
  | zero => exact h.few_roughBase c hp
  | succ k ih => exact ih.or (h.few_roughNew c hp ih (.const k))

/-- The same for a pass that is computed from the input. There are only constantly many passes, so the exponent stays
bounded. -/
theorem few_roughBefore_of_ptime (hn : PTime e n) (le : ∀ a, n a ≤ (T a).R + 1) :
    UFew e fun a => RoughBefore c (p₀ a) (n a) :=
  let ⟨k, bd⟩ := h.low (·.R + 1) le
  UFew.constCases (R := fun a (i : Fin (k + 1)) => RoughBefore c (p₀ a) i)
    (i := fun a => ⟨n a, Nat.lt_succ_of_le (bd a)⟩) (fun i => h.few_roughBefore c hp i) hn

end USetting

end Pke.IndependentFactors.Time
