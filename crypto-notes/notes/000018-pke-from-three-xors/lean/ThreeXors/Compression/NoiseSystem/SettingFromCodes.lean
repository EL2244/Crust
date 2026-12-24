import Mathlib
import ThreeXors.Compression.NoiseSpaces.FewLargeWindows
import ThreeXors.Compression.NoiseSystem.AllocationOfCodes
import ThreeXors.Compression.NoiseSystem.InputAndGuessSpaces
import ThreeXors.IndependentFactors.QuadraticGenerator.ReplacingShortTerms
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CodesForGadgets
import ThreeXors.IndependentFactors.Shifts.Reduction.ValidErrorTerms

/-! # The setting of the reduction

The last item of Construction 27.16, and Lemma 27.17(b) and (c). The codes of the signature are handed out to the
reduction for the noise factors (`tools`), to the reduction for the first component (`setting`), and to the cuts and the
coins of the noise system (`extras`). The conditions on codes hold because different holders have different sources. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Sig

open Pke.Keys Noise Shift Quad

variable {b k h : ℕ} [NeZero k] {Nd X J V Jx : Type}

/-! ## Literals belonging to a holder -/

/-- Literals of different holders have different sources. -/
theorem Held.source_ne {x x' : Holder b} {l l' : Lit Nd (codes b k h)} (hl : Held x l) (hl' : Held x' l')
    (ne : x ≠ x') : source l ≠ source l' := fun e => ne (Option.some.inj (hl.symm.trans (e ▸ hl')))

theorem held_of_source {x : Holder b} {l : Lit Nd (codes b k h)} {v} (e : source l = some v) (hv : holder v = x) :
    Held x l := by rw [Held, e, Option.map_some, hv]

/-- The color or flag of a literal is that of its holder. -/
theorem Held.bind {x : Holder b} {l : Lit Nd (codes b k h)} (hl : Held x l) {α : Type} (f : Holder b → Option α) :
    ((source l).bind fun v => f (holder v)) = f x := by
  obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 hl
  rw [e, Option.bind_some]

/-- The literals of a holder's codes belong to that holder. -/
theorem held_codeAt {x : Holder b} {u} {l : Lit Nd (codes b k h)} (hl : (codeAt x u).Own l) : Held x l :=
  hl.elim (held_of_source · rfl) fun ⟨_, e⟩ => held_of_source e rfl

/-- The pool of a source of the generator family belongs to the holder of that source. -/
theorem held_sources {i c o} {l : Lit Nd (codes b k h)} (hl : (sources i c).Own o l) : Held (.inl (i, c, o)) l := by
  rcases hl with e | e | ⟨_, _ | _ | _, e⟩ <;> exact held_of_source e rfl

/-- Two different codes of one holder have non-conflicting pools. -/
theorem apart_codeAt (x : Holder b) {u u' : Use} (ne : u ≠ u') :
    Apart (Nd := Nd) (codeAt (k := k) (h := h) x u).Own (codeAt x u').Own :=
  Code.apart_of_ne (by simpa [codeAt] using ne) fun _ _ e => ne (by cases e; rfl)

variable [Fintype Nd] [Fintype X] [DecidableEq X] [Fintype J] [Fintype V] [Fintype Jx]

/-! ## Descent data, staircase data and factor tools -/

section Fall
variable {σ : System Nd (codes b k h) X} (Φ : Quad.Frame Nd J V Jx (codes b k h) b) (lam : ℕ) (Λ : Levels σ)

/-- The descent data (Definition 20.21) whose stages have sources of the holder `x`. -/
@[reducible] noncomputable def fallAt (x : Holder b) : Fall σ where
  Λ := Λ
  J := J
  V := V
  Jx := Jx
  lam := lam
  code n r := ((x, none), .inr (Fin.ofNat (b + 1) n, r))
  half n := ((x, none), Fin.ofNat (b + 1) n)
  k := Φ.k
  area := Φ.area
  area₀ := Φ.area₀
  tag := Φ.tag
  m := Φ.m
  wordNd := Φ.wordLit.comap ⟨.node, fun _ _ => Lit.node.inj⟩
  wordJ := Φ.wordJ
  wordV := Φ.wordV
  wordJx := Φ.wordJx

/-- The staircase data (Definition 23.24) of pass `n`, on the sheet `c` of the palette `i`. -/
@[reducible] noncomputable def stair (i c : Bool) (n : ℕ) : Stair σ :=
  ⟨fallAt Φ lam Λ (.chain i c (.stair n)), mainPart (.chain i c (.stair n)), stepCell⟩

/-- The factor tools (Definition 25.9) of the sheet `c`: three codes and descent data for each sort. -/
@[reducible] noncomputable def tools (c : Bool) : Lane.Tools σ where
  lam := lam
  b := b
  rename t e := codeAt (.lane c t) (bif e then .gate else .item)
  scratch t := codeAt (.lane c t) .input
  fall t := fallAt Φ lam Λ (.lane c t)

variable {Φ lam Λ}

omit [Fintype Nd] in
/-- The literals of the stages belong to the holder `x`. -/
theorem held_fallAt {x S l} (hl : (fallAt Φ lam Λ x).Own S l) : Held x l := by
  obtain ⟨⟨_, _ | _⟩, -, e⟩ := hl <;> exact held_of_source e rfl

omit [Fintype Nd] in
/-- The sources of the stages are pairwise different. -/
theorem distinct_fallAt (x : Holder b) : (fallAt Φ lam Λ x).Distinct (b + 1) := by
  rintro ⟨n, _ | r⟩ (hn : n < _) ⟨n', _ | r'⟩ (hn' : n' < _) e <;>
    simp_all [Fall.src, Fin.ext_iff, Nat.mod_eq_of_lt]

omit [Fintype Nd] in
/-- The pool of the stages does not conflict with the codes of the same holder. -/
theorem apart_fallAt (x : Holder b) (S u) : Apart ((fallAt Φ lam Λ x).Own S) (codeAt x u).Own :=
  apart_of_source fun _ _ ⟨⟨_, r⟩, _, e⟩ hl' eq => by
    cases r <;> rcases hl' with e' | ⟨_, e'⟩ <;> cases (e.symm.trans eq).trans e'

end Fall

variable {nK : ℕ} {i : Bool} {nI : ℕ} {ids : Fin nI → (codes b k h).Label} {σ : System Nd (codes b k h) X}
  (Φ : Quad.Frame Nd J V Jx (codes b k h) b) (lam : ℕ) (Λ : Levels σ) (top : Λ.B = b + 1)

/-! ## The reduction for the noise factors -/

omit [Fintype Nd] in
include top in
/-- The factor tools satisfy (Disjoint sources) and the other conditions of Definition 25.9. -/
theorem good_tools (c : Bool) : (tools Φ lam Λ c).Good (w := world nK i ids σ) c where
  rename _ _ _ hl := (held_codeAt hl).bind Holder.helperFlag
  scratch _ _ hl := (held_codeAt hl).bind Holder.helperFlag
  fall _ _ hl := (held_fallAt hl).bind Holder.helperFlag
  apart_rename _ := apart_codeAt _ (by decide)
  apart_scratch _ e := apart_codeAt _ (by cases e <;> decide)
  apart_fall _ := apart_fallAt _ _ _
  apart_high _ e l l' hl hl' := by
    rcases hl' with hl' | hl' | hl' | hl'
    iterate 3 exact apart_codeAt _ (by cases e <;> exact nofun) l l' hl hl'
    exact (apart_fallAt _ _ _).symm l l' hl hl'
  apart_kinds _ := apart_codeAt _ nofun
  top _ := top
  distinct _ := (distinct_fallAt _).mono b.le_succ
  le_nB := le_nB

/-! ## The reduction for the first component -/

section Setting
variable (A B : Sys (world nK i ids σ)) (T : ((sources i A.me).cutLaw Φ lam Λ top).Terms) (Sec Pb W₀ W₁ : Type)
  [Fintype Sec] [DecidableEq Sec] [Fintype Pb] [Fintype W₀] [Fintype W₁]
  [Nonempty J] (κ π E : ℕ) (v₀ : Sec) (m : ℕ → ℕ) (inp : Sec → ℕ)

/-- The setting of Definition 26.8 with these codes, for the noise designs `A` and `B`. Its circuits have the inputs
`Sec`, the public bits `Pb` and the wires `W₀` and `W₁`. -/
@[reducible] noncomputable def setting : Setting where
  Nd := Nd
  X := X
  C := codes b k h
  w := world nK i ids σ
  A := A
  B := B
  Src := Ow b
  Ty := Ty b
  Cmp := Fin Φ.len → Fin (2 ^ h)
  law := ((sources i A.me).cutLaw Φ lam Λ top).withTerms T
  src c := coloredOrNone (.cls c)
  code c := mainCode (.chain i A.me (.cls c))
  renCode f n j p := mainCode (.chain i A.me (.ren f n j p))
  shCode n := mainCode (.chain i A.me (.sh n))
  stair := stair Φ lam Λ i A.me
  ht := b
  V := Sec
  Pb := Pb
  W₀ := W₀
  W₁ := W₁
  κ := κ
  π := π
  E := E
  v₀ := v₀
  sN := sN
  wB := wB
  wD := wD
  m := m
  J := J
  inp := inp

local notation "𝕋" => setting Φ lam Λ top A B T Sec Pb W₀ W₁ κ π E v₀ m inp

/-- The pool that the setting gives to a holder consists of literals of that holder. -/
theorem held_of_pool {o l} (hl : Setting.InPool 𝕋 o l) : Held (.chain i A.me o) l := by
  cases o with
  | cls c => exact hl.elim held_sources (held_of_source · rfl)
  | stair n => exact hl.elim held_fallAt fun ⟨_, e⟩ => e ▸ rfl
  | _ => exact held_of_source hl rfl

/-- Lemma 27.17(b): the setting is well colored. The condition (Cells) is `cell_eq`. -/
theorem painted : Setting.Painted 𝕋 where
  colour o a l ho hl := ((held_of_pool Φ lam Λ top A B T Sec Pb W₀ W₁ κ π E v₀ m inp hl).bind _).trans
    ((Holder.colorInPalette_chain ..).trans (congrArg _ ho))
  source_ne o o' l l' ne ho _ hl hl' := (held_of_pool Φ lam Λ top A B T Sec Pb W₀ W₁ κ π E v₀ m inp hl).source_ne
    (held_of_pool Φ lam Λ top A B T Sec Pb W₀ W₁ κ π E v₀ m inp hl')
    fun e => ne (coloredOrNone_inj ho (by simpa using e))
  src_inj _ hc _ _ e := Owner.cls.inj (coloredOrNone_inj hc e)
  code_apart c _ := apart_of_source fun l l' hl (hl' : source l' = _) e => by
    rcases hl with hl | hl | ⟨_, _ | _ | _, hl⟩ <;> cases (hl.symm.trans e).trans hl'
  mark _ _ := ⟨_, rfl⟩
  top _ _ := top
  distinct _ _ := distinct_fallAt _
  cells _ _ n (hn : n ≤ b) n' (hn' : n' ≤ b) e := by
    simpa [stepCell, Fin.ext_iff, Nat.mod_eq_of_lt, Nat.lt_succ_iff, hn, hn'] using e

/-- The constants of the setting satisfy the inequalities between term widths that the reduction needs. -/
theorem graded (other : B.me = !A.me) (levels : A.L₀ = E + 1 + (R - 1)) (pos : 1 ≤ E)
    (rich : (palette (Nd := Nd) nK i ids).LabelsUniversal nR) : Setting.Graded 𝕋 where
  other := other
  L₀_eq := levels
  E_pos := pos
  sN_zero := sN_zero
  sN_succ := sN_succ
  core := le_nC
  wB_zero := wB_zero
  wB_succ := wB_succ
  short := wB_le_nS
  wB_le := wB_le
  W_ge f n _ := W_ge f n
  wD_succ f n _ := le_trans (le_add_right (Nat.le_add_right ..)) (le_wD_succ f n)
  tag n _ := (le_wD_succ _ n).trans (wD_mono _ (Nat.succ_le_succ (le_max_left ..)))
  ride j p := wD_le_inp (.tree j p) nofun _
  rich := rich

/-- The condition (Cells). The cell of the noise products of kind `t` is the cell of the generator family for the type
whose number is `t` modulo the number of types. -/
theorem cell_eq (f : Fam R) (n t : ℕ) (ty : Ty b) (e : t % Fintype.card (Ty b) = tyNum b ty) :
    Lit.part true ((𝕋).L.cell (𝕋).me f n t).1 ((𝕋).L.cell (𝕋).me f n t).2 =
      (𝕋).law.cell ((𝕋).src ((𝕋).lastOpenedClass f n, [])) ty := by
  obtain rfl : (tyNum b).symm (Fin.ofNat _ t) = ty := (Equiv.symm_apply_eq _).2 (Fin.ext e)
  cases f <;> rfl

end Setting

/-! ## The cuts and the coins -/

variable (nK ids σ)

/-- The neutral sources of the noise system, as in Lemma 27.17(c): two bipartitions for its cuts, and for its coins the
colored sources of the palette `true`. -/
def extras : Extras (world nK false ids σ).ground where
  row := ((.free false, none), 0)
  fst := ((.free true, none), 0)
  row_ne := by simp
  free_row := ⟨fun _ hv => by simpa [holder] using exists_holder_of_colored hv, rfl⟩
  free_fst := ⟨fun _ hv => by simpa [holder] using exists_holder_of_colored hv, rfl⟩
  Co v := ∃ c o, holder v = .inl (true, c, o)
  free_co _ := fun ⟨_, _, e⟩ =>
    ⟨fun _ hv => by simpa [e] using exists_holder_of_colored hv, congrArg Holder.helperFlag e⟩
  not_co_row := by simp [holder]
  not_co_fst := by simp [holder]
  le_nP := le_rfl

omit [Fintype Nd] in
/-- Every colored source of the palette of the coins is a source of the coins. -/
theorem extras_co (ids' : Fin nI → (codes b k h).Label) (c v) (hv : (palette (Nd := Nd) nK true ids').Chain c v) :
    (extras nK ids σ).Co v := exists_holder_of_colored hv

omit [Fintype Nd] in
/-- The bipartition that defines the rows has no flag in the configuration of the coins. -/
theorem extras_row (ids' : Fin nI → (codes b k h).Label) :
    (helpers (Nd := Nd) nK true ids').own (.inr (.inl (extras nK ids σ).row)) = none := rfl

end Pke.IndependentFactors.Sig
