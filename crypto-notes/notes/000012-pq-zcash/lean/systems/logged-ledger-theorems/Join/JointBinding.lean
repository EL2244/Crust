import MainLines.Statements
import Extraction.Ledger
/-! Digests that bind jointly. Paths to shared roots are part of the messages, and the finder for Dev
is a search for a collision on listed strings. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space

/-- The search over l returns a collision of g. -/
def Found {A B : Type} (g : A → B) (l : List A) : Prop := ∃ x, search g l = some x ∧ Coll g x
theorem found_iff {A B : Type} {g : A → B} {l : List A} : Found g l ↔ ¬ NoColl g l := by
  refine ⟨fun ⟨x, hx, h⟩ n => ?_, search_spec _ _⟩
  obtain ⟨a, b⟩ := List.mem_product.mp (List.mem_of_find?_eq_some (a := (x.1, x.2)) hx)
  exact h.1 (n _ a _ b h.2)
theorem nc_sub {A B : Type} {g : A → B} {l l' : List A} (h : NoColl g l) (s : l' ⊆ l) : NoColl g l' :=
  fun a ha b hb => h a (s ha) b (s hb)

/-- The part of τ_i that round i adds, and the round. -/
def new {P R M : Type} : Tau P R M → (P × R) ⊕ M
  | .first y r => .inl (y, r)
  | .next _ m => .inr m
def round {P R M : Type} : Tau P R M → ℕ
  | .first _ _ => 0
  | .next τ _ => round τ + 1

/-- The group that a leaf record names. -/
noncomputable def grp {S : Sys} (r : S.Rec) : Option S.Sl := if S.leaf r.id then some (S.pick r.id r.nv) else none
/-- On values that fit the format of the type and group, digest i fixes what round i adds, or two of the listed strings collide under g k, k the width class of the type. -/
structure Bind (S : Sys) where
  (Cut Kd : Type)
  [fin : Fintype Kd]
  cls : S.Ty → Kd
  g : Kd → S.Str → Cut
  calls : S.Ty → S.T → List S.Str
  fit : S.Ty → Option S.Sl → S.T → Prop
  fit_of : ∀ r b, S.Check r b → ∀ i ≤ S.last r.id, fit r.id (grp r) (b.τ i)
  bind : ∀ id c τ τ', fit id c τ → fit id c τ' → round τ = round τ' → S.D id (round τ) τ = S.D id (round τ) τ' →
    NoColl (g (cls id)) (calls id τ ++ calls id τ') → new τ = new τ'
attribute [instance] Bind.fin

variable {S : Sys} (B : Bind S) (M : Main S)
@[simp] theorem round_τ (b : S.Body) (i : ℕ) : round (b.τ i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Body.τ, round, ih]
namespace Bind
/-- The strings hashed for all digests up to τ. -/
def all (id : S.Ty) : S.T → List S.Str
  | .first y r => B.calls id (.first y r)
  | .next τ m => B.calls id (.next τ m) ++ all id τ
theorem joint (id c) (b b' : S.Body) (i : ℕ)
    (h : ∀ j ≤ i, B.fit id c (b.τ j) ∧ B.fit id c (b'.τ j) ∧ S.D id j (b.τ j) = S.D id j (b'.τ j))
    (nc : NoColl (B.g (B.cls id)) (B.all id (b.τ i) ++ B.all id (b'.τ i))) : b.τ i = b'.τ i := by
  induction i with
  | zero =>
    have := B.bind id c (b.τ 0) (b'.τ 0) (h 0 le_rfl).1 (h 0 le_rfl).2.1 rfl (h 0 le_rfl).2.2 nc
    simp only [Body.τ, new, Sum.inl.injEq, Prod.mk.injEq] at this ⊢
    rw [this.1, this.2]
  | succ i ih =>
    have e := B.bind id c (b.τ (i+1)) (b'.τ (i+1)) (h _ le_rfl).1 (h _ le_rfl).2.1 (by simp) (by simpa using (h _ le_rfl).2.2)
      (nc_sub nc (by simp only [Body.τ, all]; grind))
    have := ih (fun j hj => h j (by omega)) (nc_sub nc (by simp only [Body.τ, all]; grind))
    simp only [Body.τ, new, Sum.inr.injEq] at e ⊢
    rw [this, e]

/-- The finder for Dev: read the tape to its first value, and search the strings of both values. -/
def DevWin (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := ∃ x u U, M.At x ω.1 a ∧ M.val x ω = some u ∧
  filt (M.val x) 1 u ∅ (tp x) = .fail U ∧ ∃ u' ∈ U, Found (B.g (B.cls a.rc.id)) (B.all a.rc.id u ++ B.all a.rc.id u')
theorem past_st {r r' : S.Rec} {i : ℕ} (h : r.past i = r'.past i) : ∀ j < i, r.st j = r'.st j := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro j hj
    obtain ⟨a, b⟩ := List.cons.inj h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with c | rfl
    exacts [ih b j c, a]
variable {M}
theorem grp_need {H a} (ha : a ∈ M.Need H) : grp a.rc = if S.leaf a.rc.id then some a.c else none := by
  unfold grp; split_ifs with l
  exacts [congrArg some (((loc' ha).2.2.1 l).2 _ _ (content ha)).1.symm, rfl]
theorem dev_win {ω tp a} (h : M.DevWin ω tp a) : B.DevWin M ω tp a := by
  obtain ⟨x, at', u, U, hv, hf, u', hu, _, ne, -⟩ := h
  refine ⟨x, u, U, at', hv, hf, u', hu, found_iff.mpr fun nc => ne ?_⟩
  obtain ⟨ω', -, hv'⟩ := (fail_spec _ _ _ _ _ hf).2 u' hu
  obtain ⟨a1, b1, p1, rfl⟩ := val_eq.mp hv
  obtain ⟨a2, b2, p2, rfl⟩ := val_eq.mp hv'
  have t1 := (prf_eq.mp p1).1
  have t2 := (prf_eq.mp p2).1
  obtain rfl : a = a1 := Option.some.inj ((occ_eq.mpr at').symm.trans (occ_eq.mpr t1))
  obtain ⟨e1, -, e3, e4, -⟩ := cands t1 t2 rfl
  have eg : grp a2.rc = grp a.rc := by rw [grp_need t1.2.1, grp_need t2.2.1, e1, t1.2.2.1, t2.2.2.1]
  refine B.joint _ (grp a.rc) _ _ _ (fun j hj => ⟨B.fit_of _ _ (prf_check p1) j (hj.trans t1.2.2.2.1),
    eg ▸ e1 ▸ B.fit_of _ _ (prf_check p2) j (hj.trans t2.2.2.2.1), ?_⟩) nc
  rw [← (prf_check p1).1 j (hj.trans t1.2.2.2.1), e1, ← (prf_check p2).1 j (hj.trans t2.2.2.2.1)]
  rcases hj.lt_or_eq with c | rfl
  exacts [by rw [past_st e3 j c], (Rec.of_q e4).2.2.1]
theorem MeanU_mono {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (P : Space X I) {f g : X → (I → List X) → ℝ}
    (h : ∀ ω tp, f ω tp ≤ g ω tp) : P.MeanU f ≤ P.MeanU g :=
  MeasureTheory.lintegral_mono fun _ => Filter.liminf_le_liminf (.of_forall fun _ => ENNReal.ofReal_le_ofReal (h _ _))
end Bind

/-- A head opens the first digest and shows the outer ports, without the tree and the inner ports. -/
structure Heads (S : Sys) extends Bind S where
  (Head Out : Type)
  out : S.Port → Out
  port : Head → Out
  Opens : S.Ty → Option S.Sl → Head → S.Dig → Prop
  hcalls : S.Ty → Head → List S.Str
  head : ∀ id c η y r, fit id c (.first y r) → Opens id c η (S.D id 0 (.first y r)) →
    NoColl (g (cls id)) (hcalls id η ++ calls id (.first y r)) → port η = out y
end LoggedLedger
