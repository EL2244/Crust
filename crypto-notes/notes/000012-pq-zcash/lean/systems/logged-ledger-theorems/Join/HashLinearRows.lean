import Join.SpongeCircuits
/-! A hash-linear test as rows on the inputs and outputs of its calls; reading the data is one to one. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.HL
open TapeTheorems TapeTheorems.NodeRounds
variable {B K Cp Gk Gm Rc Bd : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Gm] {ga : Gm → (Gk → K) → K} {Z : Sponge B K Cp} {Dom : Rc → Prop} {Good : Rc → Bd → Prop} (c : HL ga Z Dom Good)
abbrev Tb := c.Ca → St B K (Fin Z.R) Cp
/-- In less the Out before it, and the symbols of blocks and outputs: additive in (In, Out). -/
def dif (x : c.Ca) : c.Tb × c.Tb →+ St B K (Fin Z.R) Cp :=
  .mk' (fun t => t.1 x - (c.prev x).elim 0 t.2) fun a b => by cases c.prev x <;> simp; abel
def sy : c.Tb × c.Tb →+ (c.Ca × Bool × Fin Z.R → B) :=
  .mk' (fun t v => if v.2.1 then (t.2 v.1).1 v.2.2 else (c.dif v.1 t).1 v.2.2) fun a b => funext fun v => by
    simp only [Pi.add_apply]; split_ifs <;> simp
variable (r : Rc)
/-- The additive part of a row (capacities; conditions), and of an entry of a vector. -/
noncomputable def lin : (c.Ca × Cp) ⊕ c.test.Cn → c.Tb × c.Tb →+ K
  | .inl z => .mk' (fun t => (c.dif z.1 t).2 z.2) (by simp)
  | .inr e => ((c.test.a r e).1.toAddMonoidHom + ∑ φ, c.test.ub e φ • (c.test.γ r φ).toAddMonoidHom).comp c.sy
noncomputable def ent (w : c.test.Ve) (n : Gk) : c.Tb × c.Tb →+ K := (c.test.va r w n).1.toAddMonoidHom.comp c.sy
noncomputable def row (e : (c.Ca × Cp) ⊕ c.test.Cn) (t : c.Tb × c.Tb) : K :=
  c.lin r e t + e.elim (fun _ => 0) (fun e => (c.test.a r e).2) +
  ∑ w, ∑ j, e.elim (fun _ => 0) (c.test.g r) w j * ga j fun n => c.ent r w n t + (c.test.va r w n).2
def Rows (In : c.Tb) : Prop := ∀ e, c.row r e (In, Z.p ∘ In) = 0
noncomputable def data (In : c.Tb) : c.X → B := c.read r fun x => (c.dif x (In, Z.p ∘ In)).1
theorem rows_iff (In : c.Tb) : c.Rows r In ↔ (∀ x, (c.dif x (In, Z.p ∘ In)).2 = 0) ∧
    (∀ x a, (c.dif x (In, Z.p ∘ In)).1 a = Z.blk (spell (c.sy (In, Z.p ∘ In) ∘ c.ι r) (c.tok r x.1)) x.2 a) ∧
    c.P r (c.sy (In, Z.p ∘ In) ∘ c.ι r) := by
  have el : ∀ (s : _ → B) (t : _ ⊕ B), (t.map (c.ι r) id).elim s id = t.elim (s ∘ c.ι r) id := fun s t => by cases t <;> rfl
  refine Sum.forall.trans (and_congr (by simp [row, lin, funext_iff]) (Iff.trans (forall_congr' fun e => ?_)
    ((c.test.iff r (c.sy (In, Z.p ∘ In))).trans (and_congr_left' (by simp only [Prod.forall, el, ptok_eq]; rfl)))))
  simp [row, lin, ent, Af.ev, add_right_comm _ _ (c.test.a r e).2]
variable {r}
theorem chain {In : c.Tb} (h : ∀ x, (c.dif x (In, Z.p ∘ In)).2 = 0) (x) :
    In x = ((c.dif x (In, Z.p ∘ In)).1, 0) + (c.prev x).elim 0 fun x' => Z.p (In x') := by
  rw [← h x]; exact (sub_add_cancel _ _).symm
theorem Rows.run {In} (h : c.Rows r In) : c.Run r (c.sy (In, Z.p ∘ In) ∘ c.ι r) := fun g o =>
  let ⟨a, b, _⟩ := (c.rows_iff r In).mp h
  c.out_eq (c.chain a) g (by simp [spell, c.len_eq]) (fun i => funext (b ⟨g, i⟩)) o
/-- Reading the data is one to one from tables that meet the rows onto data whose body is good. -/
theorem eq (hr : Dom r) : Set.BijOn (c.data r) {In | c.Rows r In} {d | Good r (c.body r d)} := by
  refine ⟨fun In h => (c.iff r _ hr (Rows.run c h)).mp ((c.rows_iff r In).mp h).2.2, fun In h In' h' e => ?_, fun d g => ?_⟩
  · have u : ∀ n g, c.rk g < n → spell (c.sy (In, Z.p ∘ In) ∘ c.ι r) (c.tok r g) = spell (c.sy (In', Z.p ∘ In') ∘ c.ι r) (c.tok r g) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine fun g l => List.map_congr_left ?_
        rintro ((x | ⟨g', o⟩) | _) m
        exacts [congrFun e x, (Rows.run c h g' o).trans ((congrArg (Z.H · o) (ih g' (by have := c.down r g g' o m; omega))).trans
          (Rows.run c h' g' o).symm), rfl]
    obtain ⟨a, b, -⟩ := (c.rows_iff r In).mp h
    obtain ⟨a', b', -⟩ := (c.rows_iff r In').mp h'
    funext ⟨g, i⟩
    induction i using Fin.induction with
    | zero => rw [c.chain a, c.chain a', funext (b _), funext (b' _), u _ g (Nat.lt_succ_self _)]; rfl
    | succ i ih =>
      rw [c.chain a, c.chain a', funext (b _), funext (b' _), u _ g (Nat.lt_succ_self _)]
      simp only [prev, Fin.cases_succ, Option.elim_some, ih]
  · obtain ⟨u, ru, rfl⟩ := c.run_exists r d
    let In : c.Tb := fun x => (Z.blk (spell u (c.tok r x.1)) x.2, 0) + Z.abs (Z.blk (spell u (c.tok r x.1))) x.2
    have df : ∀ x, c.dif x (In, Z.p ∘ In) = (Z.blk (spell u (c.tok r x.1)) x.2, 0) := fun ⟨g, i⟩ =>
      sub_eq_iff_eq_add.mpr (by induction i using Fin.cases <;> rfl)
    have e : c.sy (In, Z.p ∘ In) ∘ c.ι r = u := by
      funext z
      rcases z with x | ⟨g, j⟩
      · exact (congrFun (congrArg Prod.fst (df _)) _).trans ((c.ptok_eq r u _ _).symm.trans (congrArg (Sum.elim u id) (c.located r x).choose_spec))
      · exact (c.out_eq (c.chain fun x => by rw [df]) g (by simp [spell, c.len_eq]) (fun i => by rw [df]) j).trans (ru g j).symm
    exact ⟨In, (c.rows_iff r In).mpr ⟨fun x => by rw [df], fun x a => by rw [df, e], e ▸ (c.iff r u hr ru).mpr g⟩,
      funext fun x => congrFun e (.inl x)⟩
end LoggedLedger.HL
