import Vrf.Ring.Quantum.Proof.Routes
/-! # The verifier, the liar and the true output on tables -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Vrf.Vole (val val_bind val_pure val_map val_via val_call val_ite val_ask val_ret noDraw_bind noDraw_map noDraw_via noDraw_ite fixed_eq_val)
open scoped ENNReal
section
variable {A B α β : Type} {R : A → Type} {R' : B → Type}
theorem val_up (G : Table (Two R R')) (p : Prog A R α) : val G (up p) = val (fun z => G (.inl z)) p := val_via ..
theorem val_own (G : Table (Two R R')) (p : Prog B R' α) : val G (own p) = val (fun z => G (.inr z)) p := val_via ..
theorem plain_up {p : Prog A R α} (h : NoDraw p) : NoDraw (up p : Prog _ (Two R R') α) := noDraw_via (fun _ _ => trivial) h
theorem plain_own {p : Prog B R' α} (h : NoDraw p) : NoDraw (own p : Prog _ (Two R R') α) := noDraw_via (fun _ _ => trivial) h
theorem val_forEach (G : Table R) (l : List α) (f : α → Prog A R β) : val G (forEach l f) = l.map fun a => val G (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [forEach, List.foldr_cons, val_bind, val_pure, List.map_cons] at ih ⊢; rw [ih]
theorem plain_forEach (l : List α) {f : α → Prog A R β} (h : ∀ a, NoDraw (f a)) : NoDraw (forEach l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem val_calc {W : Ideal.World} (c : Calc W α) (ω : W.Ω) : val (W.g ω) c.prog = c.val ω := by
  simpa only [c.runs, PMF.support_pure, Set.mem_singleton_iff] using Vole.val_mem_fixed (W.g ω) c.prog
end
section
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} (L : S.Listed) (ω : W.Ω) (G : Table (S.Hashes Y))
/-- The table holds the public tables ω. -/
def Holds : Prop := (fun z => G (.inl (.inl z))) = W.g ω
def stmt (u : S.Sub) : S.St × S.C := let s : S.St := ⟨(S.T.root u.ring).val ω, u.x, u.m, u.v⟩; (s, (S.inst s).val ω)
def passes (u : S.Sub) : Bool := val (fun z => G (.inl (.inr z))) (S.Γ.verify (stmt ω u) u.π)
/-- The last step of lies. -/
def lieTest (Y : Type) (x : S.St × S.Pf) : Prog _ (S.Hashes Y) Prop := up do
  let c ← up (S.inst x.1).prog
  let ok ← own (S.Γ.verify (x.1, c) x.2)
  pure (ok = true ∧ ¬ ∃ w, S.rel (x.1, c) w)
/-- Some listed value fits two keys. -/
def Twinned (l : List (Option X × V)) : Prop := ∃ c ∈ l, ∃ k k', k ≠ k' ∧ (S.F k c.1).val ω = c.2 ∧ (S.F k' c.1).val ω = c.2
variable [Fintype K] [Nonempty K]
/-- Some claim is accepted and has no witness. -/
def _root_.Vrf.Ring.Scheme.Listed.Lie (l : List (L.vrf Y).Claim) : Prop := ∃ u ∈ l.filterMap L.sub, passes ω G u = true ∧ ¬ ∃ w, S.rel (stmt ω u) w
variable {ω G} (hG : Holds ω G) (pl : S.Plain)
include hG in
theorem _root_.Vrf.Ring.Scheme.Listed.check_val (c : (L.vrf Y).Claim) : val G ((L.vrf Y).check c) =
    (L.sub c).bind fun u => if passes ω G u then some (G (.inr (u.x, u.v))) else none := by
  obtain ⟨l, x, m, π⟩ := c
  simp only [Core.Ring.check, Listed.sub]
  rcases L.ring l with _ | g
  · rfl
  rcases π with _ | ⟨v, π⟩
  · rfl
  simp only [val_bind, val_up, val_ite, Scheme.verify, val_own, val_map, val_pure, show (fun z => G (.inl (.inl z))) = W.g ω from hG, val_calc]
  rfl
include pl in
theorem _root_.Vrf.Ring.Scheme.Listed.check_plain (c : (L.vrf Y).Claim) : NoDraw ((L.vrf Y).check c) := by
  obtain ⟨l, x, m, π⟩ := c
  simp only [Core.Ring.check]
  rcases L.ring l with _ | g
  · trivial
  rcases π with _ | ⟨v, π⟩
  · trivial
  exact noDraw_bind (plain_up (plain_up (pl.root _))) fun _ => noDraw_bind (plain_up (noDraw_bind (plain_up (pl.inst _))
    fun _ => plain_own (pl.verify ..))) fun _ => noDraw_ite (fun _ => trivial) trivial
include pl in
theorem _root_.Vrf.Ring.Scheme.Listed.pick_plain (u₀) (l : List (L.vrf Y).Claim) : NoDraw (L.pick u₀ l) := by
  rw [Listed.pick]
  induction l.filterMap L.sub with
  | nil => trivial
  | cons u l ih =>
    exact noDraw_bind (plain_up (pl.root _)) fun _ => noDraw_bind (plain_up (pl.inst _)) fun _ =>
      noDraw_bind (plain_own (pl.verify ..)) fun _ => noDraw_ite trivial ih
omit [Fintype K] [Nonempty K] in
include pl in
theorem lieTest_plain (x) : NoDraw (lieTest (S := S) Y x) :=
  plain_up (noDraw_bind (plain_up (pl.inst _)) fun _ => noDraw_bind (plain_own (pl.verify ..)) fun _ => trivial)
include hG in
theorem _root_.Vrf.Ring.Scheme.Listed.pick_val (u₀) {l : List (L.vrf Y).Claim} (h : L.Lie ω G l) : val G (lieTest Y (val G (up (L.pick u₀ l)))) := by
  have e : (fun z => G (.inl (.inl z))) = W.g ω := hG
  obtain ⟨u, hu, h⟩ := h
  rw [Listed.pick]
  generalize l.filterMap L.sub = l at hu
  induction l with
  | nil => cases hu
  | cons u' l ih =>
    rw [val_up] at ih ⊢
    simp only [List.foldr_cons, val_bind, val_up, val_own, val_ite, val_pure, e, val_calc] at ih ⊢
    split_ifs with c
    · simpa only [lieTest, val_up, val_bind, val_own, val_pure, e, val_calc] using c
    · exact ih ((List.mem_cons.1 hu).resolve_left fun k => c (k ▸ h))
omit [Nonempty K] in
include hG in
theorem truth_val (plain pk x) : val G ((S.truth Y plain).at' pk x) =
    (S.chosen ω pk).map fun k => G (.inr (x, (S.F k (some x)).val ω)) := by
  have e : (fun z => G (.inl (.inl z))) = W.g ω := hG
  simp only [truth, val_bind, val_forEach, val_map, val_up, e, val_calc, chosen, anyLabeller]
  have e' : (fun k => (k, pk) ∈ Finset.univ.toList.map fun k => (k, (S.F k none).val ω)) = fun k => (S.F k none).val ω = pk := by
    funext k; simp
  by_cases h : ∃ k, (S.F k none).val ω = pk
  · have h' : ∃ k, (k, pk) ∈ Finset.univ.toList.map fun k => (k, (S.F k none).val ω) := by simpa using h
    have c : h'.choose = h.choose := by congr 1
    rw [dif_pos h, dif_pos h', c]
    simp only [val_bind, val_up, val_map, e, val_calc]; rfl
  · rw [dif_neg h, dif_neg (by simpa using h)]; rfl
omit [Fintype K] [Nonempty K] in
theorem chosen_of {l} (h : ¬ Twinned (S := S) ω l) {k} (m : (none, (S.F k none).val ω) ∈ l) : S.chosen ω ((S.F k none).val ω) = some k := by
  have e : ∃ k', (S.F k' none).val ω = (S.F k none).val ω := ⟨k, rfl⟩
  simp only [chosen, anyLabeller, dif_pos e]
  exact congrArg some (by_contra fun ne => h ⟨_, m, _, _, ne, e.choose_spec, rfl⟩)
include hG in
/-- An accepted claim that is no lie has a key in its ring. -/
theorem _root_.Vrf.Ring.Scheme.Listed.keyed (rd : L.Read) {l : List (L.vrf Y).Claim} (h : ¬ L.Lie ω G l) {c} (hc : c ∈ l) {y} (hy : val G ((L.vrf Y).check c) = some y) :
    ∃ k, (S.F k none).val ω ∈ c.1 ∧ y = G (.inr (c.2.1, (S.F k (some c.2.1)).val ω)) ∧
      (none, (S.F k none).val ω) ∈ L.rings l ∧ ∃ u ∈ l.filterMap L.sub, u.x = c.2.1 ∧ u.v = (S.F k (some c.2.1)).val ω := by
  rw [L.check_val hG] at hy
  obtain ⟨u, hu, hy⟩ := Option.bind_eq_some_iff.1 hy
  have mem : u ∈ l.filterMap L.sub := List.mem_filterMap.2 ⟨c, hc, hu⟩
  split_ifs at hy with ok
  obtain ⟨w, hw⟩ : ∃ w, S.rel (stmt ω u) w := by_contra fun n => h ⟨u, mem, ok, n⟩
  obtain ⟨o, v⟩ := S.sound ω _ w hw
  obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨S.key w, (L.keys _ g hg _).1 (rd.closed ω g _ _ o), by rw [v]; exact (Option.some.inj hy).symm,
    List.mem_flatMap.2 ⟨_, mem, List.mem_map.2 ⟨_, rd.closed ω g _ _ o, rfl⟩⟩, _, mem, rfl, v.symm⟩
end
end Vrf.Ring.Owned
