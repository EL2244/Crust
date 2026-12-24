import ThreeXors.Compression.NoiseSystem.NumberOfCodes
import ThreeXors.Compression.RunningTime.ColoredSetSystems
import ThreeXors.IndependentFactors.RunningTime.GeneratorAtPrescribedCut

/-! # Computing the signature for all codes

The signature of Construction 27.16 consists of constants, chunks and pairs of the two, so it can be listed in
polynomial time (`uCodes_sig`). Its source data (`uSources_sig`) and its configuration (`uWorld_sig`) are computable. If
the index sets are small enough, so are the injective maps for the generator family (`exists_uframe_sig`). Throughout,
`b` is the height, `k` the number of regions and `h` the number of bits in a chunk. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

/-- A fixed function that is constant outside a finite set is computable, by a lookup table. -/
theorem Pke.Unif.PTime.of_finite_ne {α I β : Type} {e : α → Tree} [Coded I] [Coded β] (f : I → β) (y : β)
    (fin : {i | f i ≠ y}.Finite) {x : α → I} (hx : PTime e x) : PTime e fun a => f (x a) := by
  have : Finite {i // f i ≠ y} := fin
  exact ((UFew.const (f · ≠ y)).dec hx).branch
    (PTime.app (fun (_ : {a // f (x a) ≠ y}) (i : {i // f i ≠ y}) => f i) (fun p => ⟨x p.1, p.2⟩) (.const _)
      hx.restrict)
    ((PTime.const y).congr fun p : {a // ¬f (x a) ≠ y} => not_not.1 p.2)

namespace Pke.IndependentFactors.Sig

open Pke.Keys Unif Noise Shift Quad

noncomputable instance (b : ℕ) : Coded (Ow b) := .ofFinite _

noncomputable instance (b k h : ℕ) [NeZero k] : (codes b k h).IsCoded where
  region := inferInstanceAs (Coded (TemplateCopy b h × Slot b))
  area := inferInstanceAs (Coded (Fin k))
  chunk := inferInstanceAs (Coded (Fin (2 ^ h)))
  plain := inferInstanceAs (Coded (TemplateCopy b h × Fin (b + 1)))
  part := inferInstanceAs (Coded (TemplateCopy b h × Use))
  cell := inferInstanceAs (Coded (Cell b))

noncomputable instance (b k h : ℕ) [NeZero k] : (template (codes b k h) b).IsCoded := instIsCodedTemplate ..

end Pke.IndependentFactors.Sig

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif Noise Shift Quad Pass Sig

variable {α : Type} {e : α → Unif.Tree} {b k : ℕ} [NeZero k] {h : α → ℕ} {Nd X J V Jx : α → Type} {i c : α → Bool}
  {x : α → Holder b}

/-- Looking up a holder among the colored ones takes polynomial time, because there are only finitely many of those. -/
theorem ptime_coloredOrNone {I : Type} [Coded I] {g : I → Owner R (Ty b)} (inj : g.Injective) {y : α → I}
    (hy : PTime e y) : PTime e fun a => coloredOrNone (g (y a)) :=
  .of_finite_ne (fun y => coloredOrNone (g y)) none
    ((Set.Finite.preimage (s := {o | o.holderColor s b ≠ none}) inj.injOn
      (inferInstanceAs (Finite {o : Owner R (Ty b) // o.holderColor s b ≠ none}))).subset fun _ ne e =>
        ne (dite_eq_right (· e))) hy

/-- The holder to which a source belongs. -/
@[ptime] theorem ptime_holder {v : ∀ a, Src (codes b k (h a))} (hv : PTime e v) : PTime e fun a => holder (v a) :=
  hv.sumElim PTime.var.fst.fst (PTime.var.sumElim PTime.var.fst.fst PTime.var.fst.fst)
@[ptime] theorem ptime_mainCode (hx : PTime e x) : PTime e fun a => mainCode (k := k) (h := h a) (x a) :=
  (hx.pair .none).pair (.const (β := Slot b) _)
@[ptime] theorem ptime_mainPart (hx : PTime e x) : PTime e fun a => mainPart (k := k) (h := h a) (x a) :=
  (hx.pair .none).pair (.const _)
@[ptime] theorem ptime_codeAt {u : α → Use} (hx : PTime e x) (hu : PTime e u) :
    PTime e fun a => codeAt (k := k) (h := h a) (x a) (u a) :=
  ptime_code ((hx.pair .none).pair hu) (fun o => .const (codeCell o)) fun o =>
    (hx.pair .none).pair (hu.pair (.const o)).inl
@[ptime] theorem ptime_stepCell {n : α → ℕ} (hn : PTime e n) : PTime e fun a => stepCell (b := b) (n a) :=
  (PTime.finOfNat (.const _) hn).inr.inr.inr

variable (hh : PTime e fun a => 2 ^ h a)
include hh

/-- The sources, regions, chunks and parts of the signature can be listed. -/
theorem uCodes_sig : UCodes e fun a => codes b k (h a) :=
  have places : Unif.Listed e fun a => TemplateCopy b (h a) := .prod (.const _) (.option (.fin hh))
  ⟨places.prod (.const _), .const (Fin k), .fin hh, places.prod (.const _), places.prod (.const _), .const (Cell b)⟩

/-- The fixed choices among regions and among chunks are computable. -/
theorem uMarks_sig : UMarks e fun a => codes b k (h a) :=
  .of_listing (uCodes_sig hh) (.listing_fin (.const k) (.univ (.fin (.const k))))
    ((PDec.ltFin PTime.var.fst PTime.var.snd).congr fun _ => fixedOrder_lt_fin)

/-- All names can be listed, because the number of regions is a constant. -/
theorem listed_names_sig : Unif.Listed e fun a => (codes b k (h a)).Area → (codes b k (h a)).Chunk :=
  .piConst (Fin k) (.fin hh)

/-- Each embedding of the template in the signature is computable. -/
theorem uCodeEmb_copy {y : ∀ a, TemplateCopy b (h a)} (hy : PTime e y) : UCodeEmb e fun a => copy (k := k) (y a) :=
  ⟨.lam (.const (Slot b)) (hy.weaken.pair .var), .const (id : Fin k → _), .const (id : Fin k → _),
    .lam (.fin hh) .var, .lam (.const (Fin (b + 1))) (hy.weaken.pair .var), .lam (.const Use) (hy.weaken.pair .var),
    .const (⇑codeCell)⟩

/-- The source data of the generator family are computable. -/
theorem uSources_sig (hi : PTime e i) (hc : PTime e c) : USources e fun a => sources (b := b) (k := k) (h := h a)
    (i a) (c a) :=
  have place := (hi.weaken.pair (hc.weaken.pair (.var (ι := fun _ => Ow b)))).inl
  ⟨ptime_mainPart place, (place.pair .none).pair (.const (β := Slot b) _), .const (Sum.inl : _ → Cell b),
    uCodeEmb_copy hh.weaken (.pair (hi.weaken.pair (hc.weaken.pair PTime.var.fst)).inl (.some PTime.var.snd))⟩

variable [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] {nK : ℕ} {nI : α → ℕ}
  {ids : ∀ a, Fin (nI a) → (codes b k (h a)).Label}

/-- The palette is computable from the reference labels `ids`. -/
theorem uPalette_sig (nodes : Unif.Listed e Nd) (hi : PTime e i) (hids : PTime e ids) :
    UPalette e fun a => palette (Nd := Nd a) nK (i a) (ids a) := by
  obtain ⟨regions, areas, chunks, plains, parts, cells⟩ := uCodes_sig (b := b) (k := k) hh
  have colour : PTime e fun _ => Holder.colorInPalette (b := b) := .const _
  refine ⟨.const _, UCodes.lit ⟨regions, areas, chunks, plains, parts, cells⟩ nodes,
    .lam (regions.sum (plains.sum parts)) ((colour.weaken.app _ _ hi.weaken).app _ _ (ptime_holder .var)),
    .ex (parts.pull _ ptree_ext) (.eq PTime.var.weaken (.litPart (.const _) .var (.const (stepCell 0)))),
    ptime_mainCode (hi.weaken.pair (PTime.var.fst.pair (ptime_coloredOrNone (g := fun y : Fam R × ℕ => .pl y.1 y.2)
      (fun _ _ e => Prod.ext (Owner.pl.inj e).1 (Owner.pl.inj e).2) PTime.var.snd))).inl,
    .pair (ptime_mainPart (hi.weaken.pair (PTime.var.fst.pair
      (ptime_coloredOrNone (g := fun y : Fam R × ℕ => .cls (Sig.openedClass y.1 y.2, [])) ?_
        (PTime.var.snd.fst.pair PTime.var.snd.snd.fst)))).inl)
      (PTime.app (fun _ t => (tyNum b).symm t) _ (.const _) (.finOfNat (.const _) PTime.var.snd.snd.snd)).some.inl,
    hids⟩
  rintro ⟨_ | _ | _ | _, _⟩ ⟨_ | _ | _ | _, _⟩ <;> simp [Sig.openedClass]

variable [∀ a, Coded (X a)] [∀ a, Fintype (X a)] {σ : ∀ a, System (Nd a) (codes b k (h a)) (X a)}

/-- The configuration is computable from the set system and the reference labels `ids`. -/
theorem uWorld_sig (hσ : USystem e σ) (hi : PTime e i) (hids : PTime e ids) :
    UWorld e fun a => world nK (i a) (ids a) (σ a) :=
  have ⟨regions, _, _, plains, parts, _⟩ := hσ.codes
  ⟨uPalette_sig hh hσ.nodes hi hids, hσ, uMarks_sig hh,
    .lam (regions.sum (plains.sum parts)) (.app (fun _ => Holder.helperFlag) _ (.const _) (ptime_holder .var)),
    .pi_const fun _ => .pi_const fun _ => ptime_mainCode (.const _),
    .pi_const fun _ => .pi_const fun _ => ptime_codeAt (.const _) (.const _),
    .pi_const fun _ => ptime_mainPart (.const _), .const fun t : Srt => (.inr (.inr (.inl t)) : Cell b),
    nP, fun _ => rfl⟩

omit hh in
/-- The injective maps for the generator family can be chosen in polynomial time, under the conditions of
`Sig.exists_generator_namings`. -/
theorem exists_uframe_sig [∀ a, Coded (J a)] [∀ a, Coded (V a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (J a)]
    [∀ a, Fintype (V a)] [∀ a, Fintype (Jx a)] {m : ℕ} (hm : 15 ≤ m) (bits : PTime e h)
    (hh : PTime e fun a => 2 ^ h a) (nodes : Unif.Listed e Nd) (hJ : Unif.Listed e J) (hV : Unif.Listed e V)
    (hJx : Unif.Listed e Jx) (cNd : ∀ a, Fintype.card (Nd a) ≤ 2 ^ (3 * h a))
    (cJ : ∀ a, Fintype.card (J a) ≤ 2 ^ (m * h a)) (cV : ∀ a, Fintype.card (V a) ≤ 2 ^ (m * h a))
    (cJx : ∀ a, Fintype.card (Jx a) ≤ 2 ^ (m * h a)) (long : frameLen b m ≤ k) (few : ∀ a, k ≤ 2 ^ h a) :
    ∃ Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (codes b k (h a)) b, UFrame e Φ ∧
      ∀ a, (Φ a).k = k ∧ (Φ a).m = m ∧ (Φ a).m' = 14 * m + 4 ∧ (Φ a).len = frameLen b m := by
  have ex a := (Sig.exists_generator_namings hm (cNd a) (cJ a) (cV a) (cJx a) long (few a)).imp fun _ h => h.2.1
  choose Φ₀ eq using ex
  obtain ⟨Φ, hΦ, good⟩ := exists_uframe (b := b) (m := m) (uCodes_sig hh) nodes hJ hV hJx bits
    (fun a => Nat.pos_of_ne_zero fun e => by simpa [card_chunk, e] using (Φ₀ a).two_le_card_chunk)
    (fun _ => card_chunk) (fun a => (Φ₀ a).wordLit.card_le.trans_eq (by rw [card_chunk, eq, pow_mul]))
    (fun a => mul_comm m _ ▸ cJ a) (fun a => mul_comm m _ ▸ cV a) (fun a => mul_comm m _ ▸ cJx a)
    (fun _ => long.trans_eq card_area.symm) fun _ => card_area.le
  refine ⟨Φ, hΦ, fun a => ⟨((Fintype.card_fin _).symm.trans (Fintype.card_congr (Φ a).area).symm).trans card_area,
    (good a).1, ?_, (good a).2⟩⟩
  have len := (good a).2
  rw [Quad.Frame.len, (good a).1] at len
  omega

end Pke.IndependentFactors.Time
