import Vrf.Ring.Quantum.Statement.Extract
import Vrf.Ring.Quantum.Proof.AnyKey
/-! # Parts 1 and 2 under a root, table by table -/
noncomputable section
namespace Vrf.Ring.Opened
open Vrf.Ring.Scheme Vrf.Ring.Owned
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Vrf.Vole (val val_bind val_pure val_map val_via val_call val_ite val_ask val_ret noDraw_bind noDraw_map noDraw_via noDraw_ite fixed_eq_val)
open Quantum (Tabled)
open scoped ENNReal
section
variable {Q G Q' α β : Type} {R : Q → Type} {RG : G → Type} {R' : Q' → Type}
theorem under_law (E : Env G RG) (r : (x : Q) → Prog G RG (R x)) (p : Prog Q R α) : (answeredBy E r).law p = E.law (p.via r) :=
  (law_route (answeredBy E r) E r id (PMF.map_id _) (fun _ _ => PMF.map_id _) p).symm
theorem under_tabled {E : Env G RG} (h : Tabled E all) {r : (x : Q) → Prog G RG (R x)} (pl : ∀ x, NoDraw (r x)) : Tabled (answeredBy E r) all := by
  obtain ⟨M⟩ := h
  refine ⟨{ Ω := M.Ω, μ := M.μ, part := fun ω => answeredBy (M.part ω) r, still := fun ω x s _ => ?_,
            mean := fun α p φ => by simp only [under_law]; exact M.mean .. }⟩
  obtain ⟨g, e⟩ := still_fixed (M.still ω) s
  exact ⟨val g (r x), (e _ _).trans (by rw [fixed_eq_val g (pl x), PMF.pure_map]; rfl)⟩
theorem lawWith_up (E : Env Q R) (E' : Env Q' R') (p : Prog Q R α) (s t) :
    lawWith (Core.beside E E').answer (up p) (s, t) = (lawWith E.answer p s).map fun r => (r.1, r.2, t) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × E.σ => (r.1, r.2, t)) (a, s)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine Eq.trans (PMF.bind_map ..) (Eq.trans ?_ (PMF.map_bind ..).symm)
    exact congrArg (E.answer x s).bind (funext fun r : R x × E.σ => ih r.1 r.2)
theorem via_anyOf (l : List α) (f : α → Prog Q R Prop) (r : (x : Q) → Prog G RG (R x)) :
    (Core.anyOf l f).via r = Core.anyOf l fun a => (f a).via r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Core.anyOf, List.foldr_cons, via_bind, via_pure] at ih ⊢; rw [ih]
theorem val_anyOf (g : Table R) (l : List α) (f : α → Prog Q R Prop) : val g (Core.anyOf l f) ↔ ∃ a ∈ l, val g (f a) := by
  induction l with
  | nil => simp [Core.anyOf]
  | cons a l ih => simp only [Core.anyOf, List.foldr_cons, val_bind, val_pure, List.mem_cons, exists_eq_or_imp] at ih ⊢; rw [ih]
theorem plain_anyOf (l : List α) {f : α → Prog Q R Prop} (h : ∀ a, NoDraw (f a)) : NoDraw (Core.anyOf l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
end
section
variable {W : Ideal.World} {K X M V Y N B α : Type} {S : Scheme W K X M V} (O : S.Opener) {a i : ℕ}
/-- A finder's calls, on the oracles of the ring VRF. -/
def back : (c : W.Z ⊕ (S.Z ⊕ O.I) ⊕ X × V) → Prog _ (S.Hashes Y) (Two W.R (O.Side Y) c)
  | .inl z => .ask (.inl (.inl z)) .ret | .inr (.inl c) => up (own (O.expand c)) | .inr (.inr a) => .ask (.inr a) .ret
theorem into_back (A : Prog _ (S.Hashes Y) α) : (A.via O.into).via (back O) = A := by
  rw [via_via, show (fun x => (O.into (Y := Y) x).via (back O)) = call from funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl, via_self]
theorem expand_plain (op : O.Plain a i) (c) : NoDraw (O.expand c) := by cases c; exacts [fun _ => trivial, op.answer _]
theorem back_plain (op : O.Plain a i) (c) : NoDraw (back (Y := Y) O c) := by
  rcases c with z | c | a; exacts [fun _ => trivial, plain_up (plain_own (expand_plain O op c)), fun _ => trivial]
/-- The test of `Opener.misses`. -/
def missTest (Y : Type) (x : S.St × S.Pf) : Prog _ (S.Hashes Y) Prop := up do
  let c ← up (S.inst x.1).prog
  let ok ← own (S.Γ.verify (x.1, c) x.2)
  let w ← own ((O.extract (x.1, c) x.2).via O.expand)
  pure (ok = true ∧ ¬ ∃ w' ∈ w, S.rel (x.1, c) w')
def handed (Y : Type) (l : List S.Sub) : Prog _ (S.Hashes Y) (List (S.St × S.Pf)) :=
  forEach l fun u => (fun root => ((⟨root, u.x, u.m, u.v⟩ : S.St), u.π)) <$> up (up (S.T.root u.ring).prog)
def missing (Y : Type) (l : List S.Sub) : Prog _ (S.Hashes Y) Prop := handed Y l >>= fun l => Core.anyOf l (missTest O Y)
abbrev Got (S : Scheme W K X M V) := S.T.Ring × K × S.T.Path × V
def getting (Y : Type) (l : List S.Sub) : Prog _ (S.Hashes Y) (List (Got S)) := (List.filterMap id <$> forEach l O.found).via (back O)
def Str (ω : W.Ω) (f : List (Got S)) : Prop := ∃ g p v, ((f.find? fun r => decide (r.2.2.2 ∉ S.T.keys r.1)).map fun r => (r.1, r.2.2)) = some (g, p, v) ∧
  v ∉ S.T.keys g ∧ (S.T.opens ((S.T.root g).val ω) p v).val ω
def Col (ω : W.Ω) (f : List (Got S)) : Prop := ∃ a k k', (((f.product f).find? fun r => decide (r.1.2.1 ≠ r.2.2.1 ∧ r.1.2.2.2 = r.2.2.2.2)).map
  fun r => ((none : Option X), r.1.2.1, r.2.2.1)) = some (a, k, k') ∧ k ≠ k' ∧ (S.F k a).val ω = (S.F k' a).val ω
variable {O}
theorem missing_plain (pl : S.Plain) (op : O.Plain a i) (l) : NoDraw (missing O Y l) :=
  noDraw_bind (plain_forEach _ fun _ => noDraw_map _ (plain_up (plain_up (pl.root _)))) fun _ => plain_anyOf _ fun _ =>
    plain_up (noDraw_bind (plain_up (pl.inst _)) fun _ => noDraw_bind (plain_own (pl.verify ..)) fun _ =>
      noDraw_bind (plain_own (noDraw_via (expand_plain O op) (op.extract ..))) fun _ => trivial)
theorem found_plain (pl : S.Plain) (op : O.Plain a i) (u) : NoDraw (O.found (Y := Y) u) := by
  refine noDraw_bind (plain_up (pl.root _)) fun _ => noDraw_bind (plain_up (pl.inst _)) fun _ =>
    noDraw_bind (plain_own (plain_up (op.extract ..))) fun w => ?_
  cases w.filter _
  exacts [trivial, noDraw_map _ (plain_up (pl.F ..))]
theorem getting_plain (pl : S.Plain) (op : O.Plain a i) (l) : NoDraw (getting O Y l) :=
  noDraw_via (back_plain O op) (noDraw_map _ (plain_forEach _ (found_plain pl op)))
/-- The extracted witness on a table. -/
def wit (O : S.Opener) (ω : W.Ω) (G : Table (S.Hashes Y)) (u : S.Sub) : Option S.Wit :=
  val (fun c => val (fun z => G (.inl (.inr z))) (O.expand c)) (O.extract (stmt ω u) u.π)
variable {ω : W.Ω} {G : Table (S.Hashes Y)} (hG : Holds ω G)
include hG
theorem missing_val (l) : val G (missing O Y l) ↔ ∃ u ∈ l, passes ω G u = true ∧ ¬ ∃ w ∈ wit O ω G u, S.rel (stmt ω u) w := by
  have e : (fun z => G (.inl (.inl z))) = W.g ω := hG
  simp only [missing, handed, val_bind, val_anyOf, val_forEach, val_map, val_up, e, val_calc, missTest, val_own, val_pure, val_via, List.mem_map,
    exists_exists_and_eq_and]
  rfl
theorem getting_val (l) (r) : r ∈ val G (getting O Y l) ↔
    ∃ u ∈ l, ∃ w ∈ wit O ω G u, S.rel (stmt ω u) w ∧ r = (u.ring, S.key w, S.path w, (S.F (S.key w) none).val ω) := by
  have e : (fun z => val G (back O (.inl z))) = W.g ω := hG
  have e' : (fun c => val G (back O (.inr (.inl c)))) = fun c => val (fun z => G (.inl (.inr z))) (O.expand c) :=
    funext fun c => by simp only [back, val_up, val_own]
  simp only [getting, val_via, val_map, val_forEach, List.mem_filterMap, List.mem_map, exists_exists_and_eq_and, id]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  simp only [Opener.found, val_bind, val_up, val_own, e, e', val_calc]
  change val _ (((wit O ω G u).filter fun w => decide (S.rel (stmt ω u) w)).elim _ _) = _ ↔ _
  cases wit O ω G u with
  | none => simp
  | some w =>
    by_cases h : S.rel (stmt ω u) w
    · simp [Option.filter, h, val_up, e, val_calc, eq_comm]
    · simp [Option.filter, h]
theorem str_of {l} {r : Got S} (m : r ∈ val G (getting O Y l)) (n : r.2.2.2 ∉ S.T.keys r.1) : Str ω (val G (getting O Y l)) := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun r : Got S => decide (r.2.2.2 ∉ S.T.keys r.1))).2 ⟨_, m, decide_eq_true n⟩)
  obtain ⟨u', -, w', -, rel, rfl⟩ := (getting_val hG _ _).1 (List.mem_of_find?_eq_some e)
  exact ⟨_, _, _, by rw [e]; rfl, by simpa using List.find?_some e, (S.sound ω _ w' rel).1⟩
variable [Fintype K] [Nonempty K] (L : S.Listed)
/-- An accepted claim has an extracted key in its ring. -/
theorem has_key {l : List (L.vrf Y).Claim} (h : ¬ val G (missing O Y (l.filterMap L.sub))) (h' : ¬ Str ω (val G (getting O Y (l.filterMap L.sub))))
    {c} (hc : c ∈ l) {y} (hy : val G ((L.vrf Y).check c) = some y) :
    ∃ k, (S.F k none).val ω ∈ c.1 ∧ y = G (.inr (c.2.1, (S.F k (some c.2.1)).val ω)) ∧
      (none, (S.F k none).val ω) ∈ L.rings l ∧ (∃ u ∈ l.filterMap L.sub, u.x = c.2.1 ∧ u.v = (S.F k (some c.2.1)).val ω) ∧
      ∃ g p, (g, k, p, (S.F k none).val ω) ∈ val G (getting O Y (l.filterMap L.sub)) := by
  rw [L.check_val hG] at hy
  obtain ⟨u, hu, hy⟩ := Option.bind_eq_some_iff.1 hy
  have mem : u ∈ l.filterMap L.sub := List.mem_filterMap.2 ⟨c, hc, hu⟩
  split_ifs at hy with ok
  obtain ⟨w, ew, hw⟩ : ∃ w ∈ wit O ω G u, S.rel (stmt ω u) w := by_contra fun n => h ((missing_val hG _).2 ⟨u, mem, ok, n⟩)
  have got := (getting_val (O := O) hG _ _).2 ⟨u, mem, w, ew, hw, rfl⟩
  have inn : (S.F (S.key w) none).val ω ∈ S.T.keys u.ring := by_contra fun n => h' (str_of hG got n)
  obtain ⟨o, v⟩ := S.sound ω _ w hw
  obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨S.key w, (L.keys _ g hg _).1 inn, by rw [v]; exact (Option.some.inj hy).symm,
    List.mem_flatMap.2 ⟨_, mem, List.mem_map.2 ⟨_, inn, rfl⟩⟩, ⟨_, mem, rfl, v.symm⟩, _, _, got⟩
omit [Fintype K] [Nonempty K] in
theorem one_key {l} (h : ¬ Col ω (val G (getting O Y l))) {r r' : Got S} (m : r ∈ val G (getting O Y l)) (m' : r' ∈ val G (getting O Y l))
    (e : r.2.2.2 = r'.2.2.2) : r.2.1 = r'.2.1 := by_contra fun ne => by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun r : Got S × Got S => decide (r.1.2.1 ≠ r.2.2.1 ∧ r.1.2.2.2 = r.2.2.2.2))).2
    ⟨(r, r'), List.pair_mem_product.2 ⟨m, m'⟩, decide_eq_true ⟨ne, e⟩⟩)
  obtain ⟨a, b⟩ := List.pair_mem_product.1 (List.mem_of_find?_eq_some e)
  obtain ⟨_, -, _, -, -, ea⟩ := (getting_val hG _ _).1 a
  obtain ⟨_, -, _, -, -, eb⟩ := (getting_val hG _ _).1 b
  have k : x.1.2.1 ≠ x.2.2.1 ∧ x.1.2.2.2 = x.2.2.2.2 := by simpa using List.find?_some e
  exact h ⟨_, _, _, by rw [e]; rfl, k.1, by have := k.2; rw [ea, eb] at this ⊢; exact this⟩
end
section
variable {W : Ideal.World} {K X M V Y N B α : Type} {S : Scheme W K X M V} {O : S.Opener} {a i : ℕ} [Fintype Y] [Nonempty Y] {E₀ : Env S.Z S.RZ}
theorem chance_back (p : W.Ω → O.Finder Y Prop) :
    chanceBy W (O.side E₀) p = chanceBy W (side E₀) fun ω => ((p ω).via (back O)).via toSide := by
  let r : (c : (S.Z ⊕ O.I) ⊕ X × V) → Prog _ (S.Side Y) (O.Side Y c) := fun | .inl c => up (O.expand c) | .inr a => .ask (.inr a) .ret
  have law (p : Prog _ (O.Side Y) Prop) : (side E₀).law (p.via r) = (O.side E₀).law p := by
    refine law_route (O.side E₀) (side E₀) r id (PMF.map_id _) (fun x t => (PMF.map_id _).trans ?_) p
    rcases x with c | a
    exacts [lawWith_up .., lawWith_call ..]
  simp only [chanceBy, ← law_fill, ← law, via_via]
  congr 3; funext ω; congr 2; funext c
  rcases c with z | c | a
  exacts [rfl, by simp only [back, r, Math.fill, up, own, via_via, via_call]; rfl, rfl]
theorem chance_two (tb : Tabled E₀ all) {p p₁ p₂ : W.Ω → Prog _ (S.Hashes Y) Prop}
    (h : ∀ ω G, fixed G (p ω) True ≤ fixed G (p₁ ω) True + fixed G (p₂ ω) True) : (chanceBy W (side E₀) fun ω => (p ω).via toSide) ≤
    (chanceBy W (side E₀) fun ω => (p₁ ω).via toSide) + chanceBy W (side E₀) fun ω => (p₂ ω).via toSide := by
  have t (p : PMF Prop) := p.apply_ne_top True
  simp only [chanceBy_eq]
  rw [← ENNReal.toReal_add (t _) (t _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t _, t _⟩) ?_
  simp only [← mean_ind_true, mean_bind, ← mean_add]
  refine mean_mono _ fun ω _ => ?_
  simp only [mean_ind_true]
  simpa using Normal.mix_pr (side_tabled E₀ tb) (c := 0) fun g => by
    simpa only [Math.fixed_via g _ _ fun c => fixed_eq_val g (drop_plain ω c), add_zero] using h ω _
variable [Fintype K] [Nonempty K] (L : S.Listed)
theorem missed_eq (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : O.missed (outerHash X V Y) E₀ (L.prover A) =
    (S.upon E₀ Y).Pr (A >>= fun l => missing O Y (l.filterMap L.sub)) := by
  simp only [missing]
  rw [Env.Pr, ← wide_law, Opener.missed, Env.Pr, Listed.prover, ← LawfulMonad.bind_assoc, via_bind (f := fun l => Core.anyOf l (missTest O Y))]
  congr 4; funext l
  rw [via_anyOf]; congr 1; funext x
  have a {α} (p : Prog W.Z W.R α) : (up (up p) : Prog _ (S.Hashes Y) α).via toWide = up (up p) := by
    simp only [up, via_via, via_call]; rfl
  have b {α} (p : Prog S.Z S.RZ α) : (up (own p) : Prog _ (S.Hashes Y) α).via toWide = own p := by
    simp only [up, own, via_via, via_call]; rfl
  have c {α β} (p : S.Base α) (f : α → S.Base β) : (up (p >>= f) : Prog _ (S.Hashes Y) β) = up p >>= fun a => up (f a) := via_bind ..
  simp only [missTest, Opener.misses, c, via_bind, a, b, Scheme.full, bind_map_left]
  rfl
omit [Fintype Y] [Nonempty Y] in
theorem extracted_back (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) (f : List (Got S) → Prop) :
    (f <$> L.extracted O A).via (back O) = A >>= fun l => f <$> getting O Y (l.filterMap L.sub) := by
  simp only [via_map, Listed.extracted, via_bind, into_back, _root_.map_bind, getting]
/-- The two further events, as one. -/
def either (O : S.Opener) (Q : W.Ω → List (L.vrf Y).Claim → List (Got S) → Prop) (ω : W.Ω) (l : List (L.vrf Y).Claim) : Prog _ (S.Hashes Y) Prop :=
  (fun f => Str ω f ∨ Q ω l f) <$> getting O Y (l.filterMap L.sub)
theorem either_le (tb : Tabled E₀ all) (pl : S.Plain) (op : O.Plain a i) (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) {Q : W.Ω → List (L.vrf Y).Claim → List (Got S) → Prop}
    {p₂ : W.Ω → Prog _ (S.Hashes Y) Prop} (h : ∀ ω G, fixed G (p₂ ω) True = mean (fixed G A) fun l => ind (Q ω l (val G (getting O Y (l.filterMap L.sub))))) :
    (chanceBy W (side E₀) fun ω => (A >>= either L O Q ω).via toSide) ≤
      qstray S.T (O.side E₀) (L.strayer O A) + chanceBy W (side E₀) fun ω => (p₂ ω).via toSide := by
  rw [qstray, chance_back]
  simp only [Listed.strayer, Functor.map_map, extracted_back]
  refine chance_two tb fun ω G => ?_
  simp only [h]
  simp only [either, Math.fixed_seq, Math.fixed_map, ← mean_ind_true, mean_bind, mean_map, fixed_eq_val G (getting_plain pl op _), mean_pure, ← mean_add]
  exact mean_mono _ fun l _ => ind_or_le _ _
omit [Fintype Y] [Nonempty Y] in
theorem split (pl : S.Plain) (op : O.Plain a i) {ω} (G : Table (S.Hashes Y)) (l : List (L.vrf Y).Claim) {Q : W.Ω → List (L.vrf Y).Claim → List (Got S) → Prop} {P P' : Prop}
    (h : let f := val G (getting O Y (l.filterMap L.sub)); ¬ val G (missing O Y (l.filterMap L.sub)) → ¬ Str ω f → ¬ Q ω l f → P → P') :
    ind P ≤ ind P' + mean (fixed G (missing O Y (l.filterMap L.sub))) ind + mean (fixed G (either L O Q ω l)) ind := by
  rw [fixed_eq_val G (missing_plain pl op _), either, fixed_eq_val G (noDraw_map _ (getting_plain pl op _)), mean_pure, mean_pure, val_map]
  refine (ind_mono fun k => ?_).trans ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl))
  by_contra n; simp only [not_or] at n
  exact n.1.1 (h n.1.2 n.2.1 n.2.2 k)
theorem one_bound (tb : Tabled E₀ all) (pl : S.Plain) (op : O.Plain a i) (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim))
    {last : List (L.vrf Y).Claim → Prog _ (S.Hashes Y) Prop} {P : Table (S.Hashes Y) → List (L.vrf Y).Claim → Prop}
    (e : ∀ G l, fixed G (last l) = .pure (P G l)) {Q : W.Ω → List (L.vrf Y).Claim → List (Got S) → Prop} {p₂ : W.Ω → Prog _ (S.Hashes Y) Prop}
    (h₂ : ∀ ω G, fixed G (p₂ ω) True = mean (fixed G A) fun l => ind (Q ω l (val G (getting O Y (l.filterMap L.sub)))))
    (h : ∀ ω G l, Holds ω G → let f := val G (getting O Y (l.filterMap L.sub))
      ¬ val G (missing O Y (l.filterMap L.sub)) → ¬ Str ω f → ¬ Q ω l f → ¬ P G l) :
    (S.upon E₀ Y).Pr (A >>= last) ≤ O.missed (outerHash X V Y) E₀ (L.prover A) + qstray S.T (O.side E₀) (L.strayer O A) +
      chanceBy W (side E₀) fun ω => (p₂ ω).via toSide := by
  rw [missed_eq, add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (either_le L tb pl op A h₂))
  refine (master E₀ (side_tabled E₀ tb) drop drop_plain (fun _ _ => rfl) (p₃ := fun _ => pure False) fun ω g => ?_).trans_eq
    (congrArg₂ (· + ·) (add_eq_right.2 (by simp only [Env.law_pure]; simp)) rfl)
  simp only [Math.fixed_seq (p := A), ← mean_ind_true, mean_bind, Math.fixed_pure, mean_pure, ind_false, zero_add, ← mean_add, e]
  refine mean_mono _ fun l _ => ?_
  simpa only [ind_false, zero_add] using split L pl op (ω := ω) (fun c => val g (drop ω c)) l (P' := False) (h ω _ l rfl)
end
theorem qRooted : QRooted := by
  intro W K X M V Y _ _ _ _ ⟨S, L, O, E₀, a, i, pl, op, tb⟩
  have ck := L.check_plain (Y := Y) pl
  have tr := (S.truth Y pl.F).plain
  have tw (f : List (L.vrf Y).Claim → _) (A) (ω) (G : Table (S.Hashes Y)) : fixed G ((fun l => Twinned (S := S) ω (f l)) <$> A) True =
      mean (fixed G A) fun l => ind (Twinned (S := S) ω (f l)) := by rw [Math.fixed_map, ← mean_ind_true, mean_map]
  refine ⟨fun A => ⟨?_, ?_⟩, fun N B β Φ A => ?_⟩
  · dsimp only
    rw [Listed.keysOf, twin_eq]
    refine one_bound L tb pl op (A ()) (P := fun G l => ∃ c ∈ l, val G ((L.vrf Y).check c) ≠ none ∧
      ¬ ∃ k ∈ c.1, val G ((L.vrf Y).check c) = val G ((S.truth Y pl.F).at' k c.2.1)) (fun G l => Math.fixed_anyOf G _ _ l fun c _ => ?_)
      (Q := fun ω l _ => Twinned ω (L.rings l)) (tw _ _) ?_
    · rw [Math.fixed_seq, fixed_eq_val G (ck c), PMF.pure_bind, Math.fixed_seq, Math.fixed_anyOf G _
        (fun k => val G ((L.vrf Y).check c) = val G ((S.truth Y pl.F).at' k c.2.1)) _ fun k _ => by
          rw [Math.fixed_map, fixed_eq_val G (tr ..), PMF.pure_map], PMF.pure_bind]; rfl
    · rintro ω G l hG f a s b ⟨c, hc, some', no⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 some'
      obtain ⟨k, m, rfl, m₀, -⟩ := has_key hG L a s hc hy
      refine no ⟨_, m, ?_⟩
      rw [truth_val hG, chosen_of b m₀, hy]; rfl
  · dsimp only
    rw [qcoll, chance_back]
    simp only [Listed.collider, Functor.map_map, extracted_back]
    refine one_bound L tb pl op (A ()) (P := fun G l => (∃ x, ∀ c ∈ l, c.2.1 = x) ∧ (l.flatMap (·.1)).toFinset.card <
      ((l.map fun c => val G ((L.vrf Y).check c)).filterMap id).toFinset.card) (fun G l => ?_) (Q := fun ω _ f => Col ω f) (fun ω G => ?_) ?_
    · rw [Math.fixed_seq, Math.fixed_mapM G _ _ l fun c _ => fixed_eq_val G (ck c), PMF.pure_bind]; rfl
    · simp only [Math.fixed_seq, Math.fixed_map, ← mean_ind_true, mean_bind, mean_map, fixed_eq_val G (getting_plain pl op _), mean_pure]; rfl
    · rintro ω G l hG f a s b ⟨⟨x, hx⟩, lt⟩
      let κ (pk : V) : K := epsilon fun k => ∃ g p, (g, k, p, pk) ∈ f
      refine lt.not_ge (le_trans (Finset.card_le_card (t := ((l.flatMap (·.1)).toFinset.image fun pk =>
        (G (.inr (x, (S.F (κ pk) (some x)).val ω)) : Y))) fun y hy => ?_) Finset.card_image_le)
      obtain ⟨_, hc, e⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hy)
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
      replace hc := hc'
      obtain ⟨k, m, rfl, -, -, g, p, got⟩ := has_key hG L a s hc e
      obtain ⟨g', p', got'⟩ := epsilon_spec (p := fun k' => ∃ g p, (g, k', p, (S.F k none).val ω) ∈ f) ⟨k, g, p, got⟩
      exact Finset.mem_image.2 ⟨_, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, m⟩), by
        rw [show κ _ = k from one_key hG b got' got rfl, hx c hc]⟩
  let last (r : List (Output X V Y) × Said V N B) : Prog _ (Two (S.Side Y) fun _ : V × X => Y) Prop := do
    let bad ← Core.anyOf r.1 fun o => Not <$> o.fair
    pure (¬ bad ∧ Φ r.2 r.1)
  have tr : qtrial (side E₀) β Φ (L.player A) = ((W.μ.bind fun ω => (Core.beside (side E₀) (.random fun _ : V × X => unif Y)).law
      (((L.judged A).run β).via (route ω) >>= last)) True).toReal := by
    rw [← Env.law_sample_seq]
    refine congrArg (Env.Pr _) (congrArg (Prog.draw _) (funext fun ω => congrArg (· >>= last) (run_via β _ _ _ (fun c => ?_) fun _ => rfl)))
    rcases c with (z | z) | a
    exacts [rfl, rfl, by rw [asPlayer, route]; cases S.holder ω a <;> rfl]
  simp only [Listed.reaches]
  rw [tr, missed_eq, Listed.pairsOf, twin_eq, ← add_assoc, add_assoc (_ + _)]
  refine le_trans ?_ (add_le_add le_rfl (either_le L tb pl op _ (Q := fun ω l _ => Twinned ω _) (tw _ _)))
  refine master E₀ (Normal.tabled_beside (side_tabled E₀ tb) _) route route_plain (route_law tb) fun ω g => ?_
  intro G
  have hG : Holds ω G := rfl
  simp only [Listed.judged, run_bind, Math.fixed_seq, Math.fixed_via g _ G fun c => fixed_eq_val g (route_plain ω c), bind_map_left,
    Math.fixed_map, ← mean_ind_true, mean_bind, mean_map, ← mean_add, fixed_eq_val G (L.outputs_plain pl _), mean_pure, last,
    fair_fixed, Math.fixed_pure]
  refine mean_mono _ fun r _ => ?_
  refine split L pl op G r.1 fun a s b w => ⟨?_, w⟩
  rintro ⟨o, ho, no⟩
  rw [L.outputs_val] at ho
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 ho
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨k, m, rfl, m₀, ⟨u, hu, ux, uv⟩, -⟩ := has_key hG L a s hc hy
  refine no ⟨_, m, ?_⟩
  have ch := chosen_of b (List.mem_append_left _ m₀)
  have ex : ∃ pk, ∃ k' ∈ S.chosen ω pk, (S.F k' (some c.2.1)).val ω = (S.F k (some c.2.1)).val ω := ⟨_, k, ch, rfl⟩
  have hd : S.holder ω (c.2.1, (S.F k (some c.2.1)).val ω) = some ((S.F k none).val ω) := by
    rw [Scheme.holder, dif_pos ex]
    obtain ⟨k', c', v'⟩ := ex.choose_spec
    obtain rfl : k' = k := by_contra fun ne => b ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩), _, _, ne,
      by rw [ux, uv]; exact v', by rw [ux, uv]⟩
    exact congrArg some ((anyLabeller S.F).fits ω [] none _ _ c').symm
  simp only [G, route, hd]; rfl
end Vrf.Ring.Opened
