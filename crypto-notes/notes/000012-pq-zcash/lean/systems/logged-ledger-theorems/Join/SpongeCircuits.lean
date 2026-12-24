import Join.HashLinearTests
/-! Whole padded sponge calls on strings of symbols; circuits of such calls; closure for a test on a circuit. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds
variable {B K Cp : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
/-- A sponge over p with R symbols of rate. A string of n symbols gets the padding pad n, then zeros, and takes
nb n + 1 blocks; the hash is the symbols oi of the last rate. -/
structure Sponge (B K Cp : Type) where
  (R σ : ℕ)
  p : St B K (Fin R) Cp → St B K (Fin R) Cp
  pad : ℕ → List B
  nb : ℕ → ℕ
  fits : ∀ n, n ≤ (nb n + 1) * R
  oi : Fin σ → Fin R
namespace Sponge
variable (Z : Sponge B K Cp)
def abs (bl : ℕ → Fin Z.R → B) : ℕ → St B K (Fin Z.R) Cp
  | 0 => 0
  | i+1 => Z.p ((bl i, 0) + abs bl i)
def blk (s : List B) (i : ℕ) (a : Fin Z.R) : B := (s ++ Z.pad s.length).getD (i * Z.R + a) 0
def H (s : List B) (o : Fin Z.σ) : B := (Z.abs (Z.blk s) (Z.nb s.length + 1)).1 (Z.oi o)
end Sponge
/-- The string that tokens spell: a token is a symbol of u or a constant. -/
def spell {V : Type} (u : V → B) (l : List (V ⊕ B)) : List B := l.map fun t => t.elim u id
theorem spell_map {V V' : Type} (u : V' → B) (f : V → V' ⊕ B) (l : List (V ⊕ B)) :
    spell u (l.map (Sum.elim f .inr)) = spell (fun v => (f v).elim u id) l := by
  simp only [spell, List.map_map]; exact List.map_congr_left fun t _ => by cases t <;> rfl

variable {Gk Gm : Type} [Fintype Gm] (ga : Gm → (Gk → K) → K) (Z : Sponge B K Cp)
/-- Good is hash-linear on records in Dom: strings Sg of fixed lengths over data X and earlier hashes, and a test P. -/
structure HL {Rc Bd : Type} (Dom : Rc → Prop) (Good : Rc → Bd → Prop) where
  (Sg X : Type)
  [fS : Fintype Sg] [fX : Fintype X]
  len : Sg → ℕ
  tok : Rc → Sg → List ((X ⊕ Sg × Fin Z.σ) ⊕ B)
  len_eq : ∀ r g, (tok r g).length = len g
  cover : ∀ r x, ∃ g, .inl (.inl x) ∈ tok r g
  rk : Sg → ℕ
  down : ∀ r g g' o, .inl (.inr (g', o)) ∈ tok r g → rk g' < rk g
  P : Rc → (X ⊕ Sg × Fin Z.σ → B) → Prop
  t : HLin ga P
  body : Rc → (X → B) → Bd
  iff : ∀ r u, Dom r → (∀ g o, u (.inr (g, o)) = Z.H (spell u (tok r g)) o) → (P r u ↔ Good r (body r (u ∘ .inl)))
attribute [instance] HL.fS HL.fX

namespace HL
variable {ga Z} {Rc Bd : Type}
/-- One test for a family of records. -/
noncomputable def all {ι Rc' : Type} [Fintype ι] {Dom : ι → Rc → Prop} {Good : ι → Rc → Bd → Prop}
    (c : ∀ i, HL ga Z (Dom i) (Good i)) (f : Rc' → ι → Rc) :
    HL ga Z (fun r => ∀ i, Dom i (f r i)) fun r (b : ι → Bd) => ∀ i, Good i (f r i) (b i) where
  Sg := Σ i, (c i).Sg
  X := Σ i, (c i).X
  len g := (c g.1).len g.2
  tok r g := ((c g.1).tok (f r g.1) g.2).map (Sum.elim (fun v => .inl (v.map (⟨g.1, ·⟩) fun z => (⟨g.1, z.1⟩, z.2))) .inr)
  len_eq r g := by simp [len_eq]
  cover r x := by
    obtain ⟨g, hg⟩ := (c x.1).cover (f r x.1) x.2
    exact ⟨⟨x.1, g⟩, List.mem_map.mpr ⟨_, hg, rfl⟩⟩
  rk g := (c g.1).rk g.2
  down r g g' o h := by
    obtain ⟨(_ | ⟨a, b⟩) | _, m, e⟩ := List.mem_map.mp h <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact (c g.1).down _ _ _ _ m
  P r u := ∀ i, (c i).P (f r i) (u ∘ Sum.map (⟨i, ·⟩) fun z => (⟨i, z.1⟩, z.2))
  t := .all fun i => (c i).t.comap (f · i) fun _ => _
  body r d i := (c i).body (f r i) fun x => d ⟨i, x⟩
  iff r u d h := forall_congr' fun i => (c i).iff _ _ (d i) fun g o => (h ⟨i, g⟩ o).trans (by rw [spell_map]; rfl)

variable {Dom : Rc → Prop} {Good : Rc → Bd → Prop} (c : HL ga Z Dom Good)
/-- Further affine conditions on the data. -/
noncomputable def also {Cn : Type} [Fintype Cn] (a : Rc → Cn → Af B K c.X) {G : Rc → Bd → Prop}
    (h : ∀ r d, Dom r → Good r (c.body r d) → ((∀ e, (a r e).ev d = 0) ↔ G r (c.body r d))) :
    HL ga Z Dom fun r b => Good r b ∧ G r b :=
  { c with
    P := _
    t := c.t.and ((HLin.lin ga a).comap id fun _ => .inl)
    iff := fun r u d x => (and_congr_left' (c.iff r u d x)).trans (and_congr_right (h r _ d)) }
/-- Vectors share wide rows: w goes to row π w, entry n of a row comes from vector sel, and weighted gates read own entries only. -/
noncomputable def merge {W : Type} [Fintype W] (π : c.t.Ve → W) (sel : W → Gk → c.t.Ve)
    (h : ∀ r e w j, c.t.g r e w j ≠ 0 → ∀ v v', (∀ n, sel (π w) n = w → v n = v' n) → ga j v = ga j v') : HL ga Z Dom Good :=
  { c with t := { c.t with
      Ve := W
      fV := inferInstance
      va := fun r x n => c.t.va r (sel x n) n
      g := fun r e x j => ∑ w, if π w = x then c.t.g r e w j else 0
      iff := fun r s => Iff.trans (forall_congr' fun e => by
        have : ∑ x, ∑ j, (∑ w, if π w = x then c.t.g r e w j else 0) * ga j (fun n => (c.t.va r (sel x n) n).ev s) =
            ∑ w, ∑ j, c.t.g r e w j * ga j fun n => (c.t.va r w n).ev s := by
          simp only [sum_mul, ite_mul, zero_mul]
          rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
          refine sum_congr rfl fun w _ => ?_
          simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
          refine sum_congr rfl fun j _ => ?_
          by_cases z : c.t.g r e w j = 0
          exacts [by simp [z], congrArg _ (h r e w j z _ _ fun n x => by rw [x])]
        rw [this]) (c.t.iff r s) } }
/-- Padding: idle strings, idle forms on bits (each in a condition of its own), idle vectors. -/
noncomputable def pad (n : ℕ × ℕ × ℕ) : HL ga Z Dom Good where
  Sg := c.Sg ⊕ Fin n.1
  X := c.X
  len := Sum.elim c.len 0
  tok r := Sum.elim (fun g => (c.tok r g).map (Sum.elim (fun v => .inl (v.map id fun z => (.inl z.1, z.2))) .inr)) fun _ => []
  len_eq r := by rintro (g | g) <;> simp [c.len_eq]
  cover r x := let ⟨g, hg⟩ := c.cover r x; ⟨.inl g, List.mem_map.mpr ⟨_, hg, rfl⟩⟩
  rk := Sum.elim c.rk 0
  down r := by
    rintro (g | g) g' o h
    · obtain ⟨(_ | ⟨a, b⟩) | _, m, e⟩ := List.mem_map.mp h <;> cases e
      exact c.down r g a b m
    · cases h
  P := _
  t := (c.t.comap id fun _ => Sum.map id fun z => (Sum.inl z.1, z.2)).and (Q := fun _ _ => True)
    ⟨Fin n.2.1, Fin n.2.2, Fin n.2.1, fun e => Pi.single e 1, 0, 0, 0, 0, by simp [Af.ev]⟩
  body := c.body
  iff r u d x := (and_iff_left trivial).trans (c.iff r _ d fun g o => (x (.inl g) o).trans (congrArg (Z.H · o) (spell_map _ _ _)))
def Run (r : Rc) (u : c.X ⊕ c.Sg × Fin Z.σ → B) : Prop := ∀ g o, u (.inr (g, o)) = Z.H (spell u (c.tok r g)) o
theorem run_exists (r : Rc) (d : c.X → B) : ∃ u, c.Run r u ∧ u ∘ .inl = d := by
  have : ∀ n, ∃ u, (∀ g o, c.rk g < n → u (.inr (g, o)) = Z.H (spell u (c.tok r g)) o) ∧ u ∘ Sum.inl = d := fun n => by
    induction n with
    | zero => exact ⟨Sum.elim d 0, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨u, h, e⟩ := ih
      refine ⟨Sum.elim d fun z => Z.H (spell u (c.tok r z.1)) z.2, fun g o l => ?_, rfl⟩
      refine congrArg (Z.H · o) (List.map_congr_left ?_)
      rintro ((x | ⟨g', o'⟩) | _) m
      exacts [congrFun e x, h g' o' (by have := c.down r g g' o' m; omega), rfl]
  obtain ⟨u, h, e⟩ := this (univ.sup c.rk + 1)
  exact ⟨u, fun g o => h g o (Nat.lt_succ_of_le (le_sup (mem_univ g))), e⟩
/-- The calls of the permutation, chained string by string. -/
abbrev Ca := Σ g : c.Sg, Fin (Z.nb (c.len g) + 1)
def prev (x : c.Ca) : Option c.Ca := Fin.cases none (fun i => some ⟨x.1, i.castSucc⟩) x.2
def ptok (r : Rc) (x : c.Ca × Fin Z.R) : (c.X ⊕ c.Sg × Fin Z.σ) ⊕ B :=
  (c.tok r x.1.1 ++ (Z.pad (c.len x.1.1)).map Sum.inr).getD (x.1.2 * Z.R + x.2) (.inr 0)
theorem ptok_eq (r u) (x : c.Ca) (a) : (c.ptok r (x, a)).elim u id = Z.blk (spell u (c.tok r x.1)) x.2 a := by
  have : spell u (c.tok r x.1) ++ Z.pad (c.len x.1) = spell u (c.tok r x.1 ++ (Z.pad (c.len x.1)).map .inr) := by
    simp [spell, Function.comp_def]
  rw [Sponge.blk, show (spell u (c.tok r x.1)).length = c.len x.1 by simp [spell, c.len_eq], this]
  exact (List.getD_map _ _ (fun t : _ ⊕ B => t.elim u id)).symm
theorem located (r x) : ∃ z, c.ptok r z = .inl (.inl x) := by
  obtain ⟨g, hg⟩ := c.cover r x
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem hg
  have f := (c.len_eq r g ▸ hn).trans_le (Z.fits _)
  have R0 : 0 < Z.R := Nat.pos_of_ne_zero fun z => by simp [z] at f
  refine ⟨(⟨g, n / Z.R, (Nat.div_lt_iff_lt_mul R0).mpr f⟩, ⟨n % Z.R, Nat.mod_lt _ R0⟩), ?_⟩
  simp only [ptok, Nat.div_add_mod']
  rw [List.getD_append _ _ _ _ hn, List.getD_eq_getElem _ _ hn, e]
/-- A place of each datum in the blocks; where data and hashes stand among the symbols of the calls. -/
noncomputable def loc (r x) := (c.located r x).choose
noncomputable def ι (r : Rc) : c.X ⊕ c.Sg × Fin Z.σ → c.Ca × Bool × Fin Z.R :=
  Sum.elim (fun x => ((c.loc r x).1, false, (c.loc r x).2)) fun z => (⟨z.1, Fin.last _⟩, true, Z.oi z.2)
/-- The test on calls: each block symbol is its token, and P. -/
noncomputable def test := (HLin.ties ga (fun _ (z : c.Ca × Fin Z.R) => (z.1, false, z.2)) fun r z => (c.ptok r z).map (c.ι r) id).and
  (c.t.comap id c.ι)
noncomputable def read (r : Rc) (bl : c.Ca → Fin Z.R → B) (x : c.X) : B := bl (c.loc r x).1 (c.loc r x).2
theorem out_eq {bl : c.Ca → Fin Z.R → B} {st : c.Ca → St B K (Fin Z.R) Cp} (h : ∀ x, st x = (bl x, 0) + (c.prev x).elim 0 fun x' => Z.p (st x')) (g)
    {s} (l : s.length = c.len g) (e : ∀ i, bl ⟨g, i⟩ = Z.blk s i) (o) : (Z.p (st ⟨g, Fin.last _⟩)).1 (Z.oi o) = Z.H s o := by
  have : ∀ i, Z.p (st ⟨g, i⟩) = Z.abs (Z.blk s) (i + 1) := fun i => by
    induction i using Fin.induction with
    | zero => rw [h, e]; rfl
    | succ i ih => rw [h, e]; simp only [prev, Fin.cases_succ, Option.elim_some, ih]; rfl
  rw [this, Sponge.H, l]; rfl
end HL

section close
variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : Sys F2 B K J I A1 A2 T2 E σ Q} {Z} {H Rr Ep JK Sp Rc Bd : Type} [Fintype Cp] [Fintype H] [Fintype Rr]
  [Fintype Ep] [Fintype JK] [Fintype Sp] {Dom : Rc → Prop} {Good : Rc → Bd → Prop} (c : HL (gates S) Z Dom Good)
  {hw : H → Fin Z.R → K} {h : Holds S Z.p hw Rr Ep} {k : Fin S.cb} (L : Fits c.Ca c.test.Bf c.test.Ve c.test.Cn h k JK Sp) (x0 : c.Ca)
noncomputable abbrev HL.sh := c.test.shape c.prev x0
/-- The body that a word holds. -/
noncomputable def HL.slice (r : Rc) (Ω : A1 → T2 → K) : Bd := c.body r (c.read r (L.parse (c.sh x0) Ω).1)
/-- Closure down to Good: bit solutions have good words, and good data extend to a solution. -/
theorem HL.closure (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (hco : S.co k = L.co) (hU : S.U k = L.U (c.sh x0))
    {r : Rc} (hr : Dom r) :
    (∀ W, S.Eqs W k (L.Γ (c.sh x0) (c.test.coef H r)) 0 → Good r (c.slice L x0 r (S.word W k))) ∧
    ∀ d, Good r (c.body r d) → ∃ W0 : _ → Fin S.k → F2, ∀ W, (∀ x, W (L.pr x) = W0 x) →
      S.Eqs W k (L.Γ (c.sh x0) (c.test.coef H r)) 0 ∧ c.slice L x0 r (S.word W k) = c.body r d := by
  obtain ⟨a, b⟩ := L.closure (c.sh x0) (c.test.coef H r) hco ok tr hU 0
  have z : L.rhs 0 = 0 := funext fun e => by
    unfold Fits.rhs Function.extend; split_ifs with x
    · rcases Classical.choose x with _ | _ | _ | _ | _ <;> rfl
    · rfl
  rw [z] at a b
  have el : ∀ (s : _ → B) (t : _ ⊕ B), (t.map (c.ι r) id).elim s id = t.elim (s ∘ c.ι r) id := fun s t => by cases t <;> rfl
  refine ⟨fun W e => ?_, fun d g => ?_⟩
  · obtain ⟨st, ru, t⟩ := a W e
    obtain ⟨t1, t2⟩ := (c.test.test _ _ _ _ _ _ _ _).mp t
    exact (c.iff r _ hr fun g o => c.out_eq ru g (by simp [spell, c.len_eq])
      (fun i => funext fun a => (t1 (⟨g, i⟩, a)).trans ((el _ _).trans (c.ptok_eq _ _ _ _))) o).mp t2
  · obtain ⟨u, ru, rfl⟩ := c.run_exists r d
    obtain ⟨st, rs, -⟩ := runs_unique (p := Z.p) (c.sh x0) (fun x => x.2) (by
      rintro ⟨g, i⟩ x' e
      induction i using Fin.cases with
      | zero => cases e
      | succ i => cases e; simp) fun x a => (c.ptok r (x, a)).elim u id
    have rd : c.read r (fun x a => (c.ptok r (x, a)).elim u id) = u ∘ .inl := funext fun x =>
      congrArg (Sum.elim u id) (c.located r x).choose_spec
    have e : sym Z.p (fun x a => (c.ptok r (x, a)).elim u id) st ∘ c.ι r = u := funext fun
      | .inl x => congrFun rd x
      | .inr z => (c.out_eq rs z.1 (by simp [spell, c.len_eq]) (fun i => funext fun a => c.ptok_eq _ _ _ _) z.2).trans
        (ru _ _).symm
    obtain ⟨W0, w⟩ := b _ st 0 rs ((c.test.test _ _ _ _ _ _ _ _).mpr ⟨fun z => by rw [el, e]; rfl, by
      show c.P r (_ ∘ c.ι r); rw [e]; exact (c.iff r u hr ru).mpr g⟩)
    exact ⟨W0, fun W x => ⟨(w W x).1, by rw [HL.slice, (w W x).2, rd]⟩⟩
end close
end LoggedLedger
