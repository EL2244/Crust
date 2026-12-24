import ThreeXors.IndependentFactors.RunningTime.ShiftCutsAndWindows
import Foundations.PolyTime.Calculus.Tactic

/-! # Deciding which objects are valid

For a computable setting and naming, it is decidable in polynomial time whether an item, leaf, wire, unknown, batch,
bin, header or base root is valid (Definitions 26.14 to 26.17 and 26.21). Each condition is rewritten as a fixed formula
in functions that are already known to be computable. Some tests first check that the pass is in range, because the
bounds of a pass are computable only then. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Unif

variable {α : Type} {e : α → Unif.Tree} {S : α → Ledger} [∀ a, (S a).toSetting.IsCoded]

/-- It is decidable whether classes form an antichain. -/
@[ptime] theorem pdec_antichain {Rc Ty : α → Type} [∀ a, Coded (Rc a)] [∀ a, Coded (Ty a)]
    {t : ∀ a, Multiset (NodeClass (Rc a) (Ty a))} (ht : PTime e t) : PDec e fun a => Antichain (t a) :=
  .multisetPairwise ht (fun _ => ⟨fun _ _ h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩) (by ptime)

namespace ULedger

variable (h : ULedger e S) {i j n : α → ℕ} {b : α → Bool} {u : ∀ a, Use (S a).toSetting} {f : ∀ a, Fam (S a).R}
  {y : ∀ a, Tg (S a).toSetting} {r : ∀ a, Root (S a).toSetting} {d : ∀ a, Head (S a).toSetting}
  {π : ∀ a, Payee (S a).toSetting} {x : ∀ a, (S a).GridOf} {l : ∀ a, Lit (S a).Nd (S a).C} {Y : ∀ a, (S a).Carriers}

/-- Being a junta on at most `n` bits is decidable. -/
@[ptime] theorem isSel {s : ∀ a, Sel (S a).toSetting} (hs : PTime e s) (hn : PTime e n) :
    PDec e fun a => (S a).IsSel (s a) (n a) := (PDec.leNat (Sel.ptime_S hs).card hn).and (Sel.pdec_local hs)

/-- The same for the bound `2 ^ n`, which need not itself be computable. -/
@[ptime] theorem isSel_pow {s : ∀ a, Sel (S a).toSetting} (hs : PTime e s) (hn : PTime e n) :
    PDec e fun a => (S a).IsSel (s a) (2 ^ n a) :=
  (PDec.le_pow (Sel.ptime_S hs).card (.const 2) hn).and (Sel.pdec_local hs)

include h

/-- Being a key core is decidable. -/
@[ptime] theorem isKey {π : ∀ a, Plane (S a).p} {K : ∀ a, (S a).LitSet} (hπ : PTime e π) (hb : PTime e b)
    (hK : PTime e K) : PDec e fun a => (S a).IsKey (π a) (b a) (K a) :=
  PDec.congr (p := fun a => (S a).w.IsCore (S a).me (π a) (b a) (K a) ∧
    ((π a).pass = 0 → ∀ l ∈ K a, ¬(S a).Late (π a).chain l)) (by ptime)
    fun _ => ⟨fun v => ⟨v.1, v.2⟩, fun v => ⟨v.1, v.2⟩⟩
@[ptime] theorem isItem {x : ∀ a, Shift.Item (S a).toSetting} (hx : PTime e x) : PDec e fun a => (S a).IsItem (x a) :=
  PDec.congr (p := fun a => (S a).A.IsName (x a).y ∧ ((x a).y.plane.chain = .inp ∧ (x a).y.plane.level = 0) ∧
    (S a).IsKey (x a).y.plane (x a).a (x a).K ∧ (S a).IsSel (x a).sel (2 ^ ((x a).y.plane.pass + 2)) ∧
    (x a).y.j = (S a).nm.pay (.sel (x a).sel)) (by ptime [isSel_pow])
    fun _ => ⟨fun v => ⟨v.1, v.2, v.3, v.4, v.5⟩, fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩⟩
@[ptime] theorem isLeaf {l : ∀ a, Leaf (S a).toSetting} (hl : PTime e l) : PDec e fun a => (S a).IsLeaf (l a) := by
  unfold Ledger.IsLeaf
  ptimes
@[ptime] theorem isWire {g : ∀ a, Wire (S a).toSetting} (hg : PTime e g) : PDec e fun a => (S a).IsWire (g a) := by
  unfold Ledger.IsWire
  ptimes

/-- It is decidable whether a wire may stand on a given side of an unknown of a track. -/
@[ptime] theorem onSide {g : ∀ a, Option (Wire (S a).toSetting)} (hf : PTime e f) (hb : PTime e b) (hg : PTime e g) :
    PDec e fun a => (S a).OnSide (f a) (b a) (g a) := by
  -- Restate the condition without quantifiers over items and paths, by looking at the last step of the path.
  refine PDec.congr (p := fun a => match f a with
    | .gate _ => ∀ g' ∈ g a, (match g' with | .slot (.tree ..) .. => True | _ => False)
    | .tree j _ => b a = true ∧ g a = none ∨ ∃ x ∈ (g a).bind Wire.tree, ∃ c ∈ x.2.reverse.head?,
        x.1.y.plane.pass = j ∧ c.1.map Prod.snd = bif b a then some 1 else (c.1.map fun _ => 0)
    | _ => False) ?_ fun a => ?_
  · pcases hf <;> ptime
    ptimes
  · cases f a <;> simp only [Ledger.OnSide]
    · obtain _ | _ | _ | ⟨_ | _ | _, _⟩ := g a <;> simp
    · refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨g', i, β, c, eg, e, pass, side⟩
        refine ⟨_, by simpa [eg] using e, c, by simp, pass, ?_⟩
        obtain ⟨e, eb⟩ | ⟨ty, e⟩ := side
        · simp [e, eb]
        · cases hb : b a <;> simp [e, hb]
      · rintro ⟨⟨i, β⟩, e, c, last, pass, side⟩
        obtain ⟨g', eg, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨β, rfl⟩ := List.getLast?_eq_some_iff.1 (List.head?_reverse ▸ last)
        refine ⟨g', i, β, c, eg, e, pass, ?_⟩
        obtain ⟨_ | ⟨ty, z⟩, w⟩ := c <;> cases hb : b a <;> simp_all

/-- Being an unknown of a track, level and pass is decidable. -/
@[ptime] theorem isPay (hf : PTime e f) (hj : PTime e j) (hi : PTime e i) (hπ : PTime e π) :
    PDec e fun a => (S a).IsPay (f a) (j a) (i a) (π a) := by
  unfold Ledger.IsPay
  ptimes [isSel_pow, PDec.ballOption]

/-- It is decidable whether a grid fits the reference label with a given number. -/
@[ptime] theorem fits (hi : PTime e i) (hx : PTime e x) : PDec e fun a => (S a).Fits (i a) (x a) := by
  unfold Ledger.Fits
  ptime

/-- It is decidable whether the tags of an unknown fit a reference label and have given grades. -/
@[ptime] theorem tagged {dep : ∀ a, (S a).p.Ix → ℕ} (hi : PTime e i) (hdep : PTime e dep) (hπ : PTime e π) :
    PDec e fun a => (S a).Tagged (i a) (dep a) (π a) := by
  unfold Ledger.Tagged
  ptime
theorem pdec_isFormat {k : ∀ a, BatchFormat (S a).toSetting} (hf : PTime e f) (hi : PTime e i) (hk : PTime e k)
    (le : ∀ a, i a ≤ (S a).R + 1) : PDec e fun a => (S a).IsFormat (f a) (i a) (k a) :=
  have := (h.setting.sN hi le).1
  PDec.congr (p := fun a => (∀ q, (k a).dep q ≤ (S a).R ∧ (k a).depT q ≤ (S a).R) ∧
    ((k a).grade = 0 ∨ f a = .inp ∧ (k a).grade < max (i a) 2) ∧ Antichain ((k a).TM + ((k a).TN : Multiset _)) ∧
    (∀ c ∈ (k a).TM + ((k a).TN : Multiset _), c.1.Old (f a) (i a)) ∧
    (∀ c ∈ (k a).TN, (S a).col (.cls c) = some (f a, max (i a) 1)) ∧
    (∀ c ∈ (k a).TM, (S a).col (.cls c) = some (f a, 2)) ∧
    (i a ≤ 1 → (k a).TM.card ≤ (S a).sN (i a) ∧ ∃ c ∈ (k a).TN, (k a).TN = [(c.1, [])] ∧ c.1.Entry) ∧
    (i a = 0 → ∀ c ∈ (k a).TM + ((k a).TN : Multiset _), c.1 ≠ .copy (f a)) ∧
    (2 ≤ i a → (k a).TM = 0 ∧ (k a).TN ≠ [] ∧ (k a).TN.length ≤ (S a).sN (i a)))
    (by ptime [PDec.ballMultiset, PTime.multisetAdd, PTime.multisetZero]) fun _ =>
    ⟨fun v => ⟨v.1, v.2, v.3, v.4, v.5, v.6, fun le => (v.7 le).imp_right fun ⟨c, e, h⟩ => ⟨(c, []), by simp [e], e, h⟩,
      v.8, v.9⟩, fun ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ =>
      ⟨v1, v2, v3, v4, v5, v6, fun le => (v7 le).imp_right fun ⟨c, _, h⟩ => ⟨c.1, h⟩, v8, v9⟩⟩

/-- Being a batch is decidable. -/
@[ptime] theorem isUse (hu : PTime e u) : PDec e fun a => (S a).IsUse (u a) :=
  PDec.congr (p := fun a => (u a).pass ≤ (S a).R ∧ (S a).IsFormat (u a).chain (u a).pass (u a).kind ∧
    IsStage (u a).chain (u a).level ∧ ((u a).pass = 0 ↔ (u a).slot false ≠ (u a).slot true) ∧ (u a).id < (S a).L.nI)
    (.and' (by ptime) (.and (h.restrict.pdec_isFormat (by ptime) (by ptime) (by ptime) fun q => Nat.le_succ_of_le q.2)
      (by ptime))) fun _ => ⟨fun v => ⟨v.2, v.5, v.1, v.3, v.4⟩, fun ⟨v2, v5, v1, v3, v4⟩ => ⟨v1, v2, v3, v4, v5⟩⟩

/-- Being a carrier of a batch is decidable. -/
@[ptime] theorem isCar (hu : PTime e u) (hπ : PTime e π) (hn : PTime e n) (hY : PTime e Y) :
    PDec e fun a => (S a).IsCar (u a) (π a) (n a) (Y a) := by
  unfold Ledger.IsCar
  ptimes

/-- Being a bin of a batch is decidable. -/
theorem isTg (hu : PTime e u) (hy : PTime e y) (le : ∀ a, (u a).pass ≤ (S a).R) :
    PDec e fun a => (S a).IsTg (u a) (y a) :=
  have := (h.setting.W (Use.ptime_chain hu) (Use.ptime_pass hu) fun a => Nat.le_succ_of_le (le a)).1
  PDec.congr (p := fun a => (S a).IsPay (u a).chain (u a).level (u a).pass (y a).2 ∧
    (S a).Tagged (u a).id (u a).kind.depT (y a).2 ∧
    (S a).IsCar (u a) (y a).2 ((S a).p.W (u a).chain (u a).pass) (y a).1) (by ptime)
    fun _ => ⟨fun v => ⟨v.1, v.2, v.3⟩, fun v => ⟨v.1, v.2.1, v.2.2⟩⟩

/-- Being a mark of a given grade is decidable. -/
@[ptime] theorem markOf (hn : PTime e n) (hl : PTime e l) : PDec e fun a => (S a).MarkOf (n a) (l a) :=
  (UFew.le h.setting.R).bex (by ptime)
@[ptime] theorem pdec_isEntryLiteral (hu : PTime e u) (hl : PTime e l) :
    PDec e fun a => (S a).IsEntryLiteral (u a) (l a) := by
  have := (h.setting.palette.pdec_exists_color (P := fun a g _ => g.Above (u a).chain) h.setting.me hl (by ptime)).congr
    (q := fun a => ∃ g q, g.Above (u a).chain ∧ (S a).L.litColor (l a) = some ((S a).me, g, q))
    fun _ => by simp only [and_comm]
  have := h.setting.fewOwners.ball (Q := fun a o => o.FirstUsedAt (u a).chain 1 → ¬(S a).SharesSource o (l a))
    (by ptime)
  unfold Ledger.IsEntryLiteral
  ptime

/-- Being a header is decidable once its batch is known to be valid. -/
private theorem isHead_of_isUse (hd : PTime e d) (use : ∀ a, (S a).IsUse (d a).use) :
    PDec e fun a => (S a).IsHead (d a) :=
  have le (a) := Nat.le_succ_of_le (use a).pass
  have := (h.setting.wD (f := fun a => (d a).use.chain) (by ptime) (by ptime) le).1
  have := (h.setting.wB (by ptime) le).1
  PDec.congr (p := fun a => let S := S a; let d : Head S.toSetting := d a
    S.IsPay d.use.chain d.use.level d.use.pass d.pay ∧ S.Tagged d.use.id d.use.kind.depT d.pay ∧
    S.IsCar d.use d.pay (S.wD d.use.chain d.use.pass) d.Y ∧ Fresh (S.MarkOf d.use.kind.grade) (S.wB d.use.pass) d.mu ∧
    (d.use.pass ≤ 1 → S.L.Cut S.me d.use.chain d.use.pass (S.wD d.use.chain d.use.pass) d.ka ∧
      S.Fits d.use.id d.ka ∧ Fresh (S.IsEntryLiteral d.use) (S.wB d.use.pass) d.be) ∧
    match d.Y with | .win x => d.ka = x.drop d.use.chain ∧ d.be = d.mu | _ => True) (by ptimes) fun a =>
    ⟨fun v => ⟨v.2, v.3, v.4, v.5, v.6, by split; exacts [v.7 _ ‹_›, trivial]⟩,
      fun ⟨v2, v3, v4, v5, v6, v7⟩ => ⟨use a, v2, v3, v4, v5, v6, fun _ e => by simpa only [e] using v7⟩⟩

/-- Being a header is decidable. -/
@[ptime] theorem isHead (hd : PTime e d) : PDec e fun a => (S a).IsHead (d a) :=
  .of_guard (h.isUse (Head.ptime_use hd)) (h.restrict.isHead_of_isUse hd.restrict fun q => q.2) fun _ v => v.use
@[ptime] theorem admits (hu : PTime e u) (hr : PTime e r) : PDec e fun a => (S a).Admits (u a) (r a) := by
  unfold Ledger.Admits
  ptimes

/-- It is decidable whether a carrier is near a header. -/
theorem near (hd : PTime e d) (hY : PTime e Y) (le : ∀ a, (d a).use.pass ≤ (S a).R) :
    PDec e fun a => (S a).Near (d a) (Y a) := by
  refine .and (h.isTg (by ptime) (by ptime) le) ?_
  pcases hY <;> ptimes

/-- It is decidable whether a noise product is in use. -/
@[ptime] theorem isPlane {π : ∀ a, Plane (S a).p} (hπ : PTime e π) : PDec e fun a => (S a).IsPlane (π a) := by
  unfold Ledger.IsPlane
  ptime

/-- Being a bin of a batch at the inputs is decidable. -/
theorem isUse_isTg (hu : PTime e u) (hy : PTime e y) :
    PDec e fun a => (S a).IsUse (u a) ∧ (u a).chain = .inp ∧ (S a).IsTg (u a) (y a) :=
  .and' (h.isUse hu) (.and (by ptime) (h.restrict.isTg hu.restrict hy.restrict fun q => q.2.pass))

/-- Being a base root is decidable. -/
@[ptime] theorem isBase (hr : PTime e r) : PDec e fun a => (S a).IsBase (r a) := by
  unfold Ledger.IsBase
  ptimes [isUse_isTg]

end ULedger

end Pke.IndependentFactors.Time
