import Vrf.Ring.Quantum.Proof.HonestModel
/-! # The games as means over tables -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open Quantum (Tabled)
open scoped ENNReal
section
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}
@[simp] theorem fixed_up (g : (x : Q) → R x) (g' : (x : Q') → R' x) (p : Prog Q R α) : fixed (Math.join g g') (up p) = fixed g p :=
  fixed_via (fun _ => rfl) p
@[simp] theorem fixed_own (g : (x : Q) → R x) (g' : (x : Q') → R' x) (p : Prog Q' R' α) : fixed (Math.join g g') (own p) = fixed g' p :=
  fixed_via (fun _ => rfl) p
/-- The host that runs `k` on the table `g`. -/
def through (g : (x : Q') → R' x) (k : (x : Q) → Prog Q' R' (R x)) (x : Q) (u : Unit) : PMF (R x × Unit) := (fixed g (k x)).map (·, u)
theorem mean_via (g : (x : Q') → R' x) (k : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (φ) :
    mean (fixed g (p.via k)) φ = mean (lawWith (through g k) p ()) fun r => φ r.1 := by
  induction p with
  | ret a => simp [Prog.via, fixed, lawWith]
  | draw d f ih => simp only [Prog.via, fixed, lawWith, mean_bind, ih]
  | ask x f ih =>
    refine (congrArg (mean · φ) (Math.fixed_seq g (k x) _)).trans ?_
    simp only [lawWith, through, mean_bind, mean_map, ih]
theorem noDraw_of {a o : Q → Bool} {Z : Type} {V : Z → Type} {p : Prog Q R α} {j} (r : Reads a o p j) {k : (x : Q) → Prog Z V (R x)}
    (hk : ∀ x, NoDraw (k x)) : NoDraw (p.via k) := Hop.noDraw_via r.noDraw hk
end
variable {W : Ideal.World} {K X M V Y α β τ ρ Q : Type} {R : Q → Type} {S : Scheme W K X M V} {U : ℕ}
  [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] (g : (z : S.Z) → S.RZ z)
/-- The mean over the public oracles and the outer hash. -/
def across (W : Ideal.World) (φ : W.Ω → (X × V → Y) → ℝ≥0∞) : ℝ := (mean W.μ fun ω => mean (unif (X × V → Y)) (φ ω)).toReal
theorem upon_pr (p : Prog _ (S.Hashes Y) Prop) : (S.upon (.fixed g) Y).Pr p = across W fun ω H => mean (fixed (tab ω g H) p) ind := by
  rw [Env.Pr, ← mean_ind_true, upon, outerHash, ((drawn_world W).beside (drawn_fixed g)).mean_beside drawn_random]
  simp only [mean_bind, mean_map, mean_pure]; rfl
theorem wide_pr (p : S.Wide (Outs X V Y) Prop) : (S.wide (outerHash X V Y) (.fixed g)).Pr p =
    across W fun ω H => mean (fixed (Math.join (Math.join (W.g ω) H) g) p) ind := by
  rw [Env.Pr, ← mean_ind_true, wide, outerHash, ((drawn_world W).beside drawn_random).mean_beside (drawn_fixed g)]
  simp only [mean_bind, mean_map, mean_pure]; rfl
theorem by_pr (p : W.Ω → Prog _ (Two W.R (S.Sides Y)) Prop) : chanceBy W (Core.beside (.fixed g) (outerHash X V Y)) p =
    across W fun ω H => mean (fixed (Math.join (W.g ω) (Math.join g H)) (p ω)) ind := by
  rw [chanceBy, ← mean_ind_true, mean_bind, across]; congr 2; funext ω
  rw [outerHash, (drawn_fixed _).mean_beside ((drawn_fixed g).beside drawn_random)]
  simp only [mean_bind, mean_map, mean_pure]; rfl
omit [Fintype X] [Fintype V] in
theorem rep_upon (p : Prog _ (S.Hashes Y) Prop) : Rep fun E => (S.upon E Y).Pr p :=
  ⟨_, fun _ => congrArg (fun q : PMF Prop => (q True).toReal) ((Core.Proof.law_inline ..).symm.trans (law_left ..))⟩
omit [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] in
theorem rep_wide (E' : Env _ (Outs X V Y)) (p : S.Wide (Outs X V Y) Prop) : Rep fun E => (S.wide E' E).Pr p :=
  ⟨_, fun _ => congrArg (fun q : PMF Prop => (q True).toReal) (law_left ..)⟩
omit [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] in
theorem rep_by (E' : Env _ (Outs X V Y)) (p : W.Ω → Prog _ (Two W.R (S.Sides Y)) Prop) : Rep fun E => chanceBy W (Core.beside E E') p :=
  ⟨sample W.μ >>= fun ω => Core.Proof.inline E' (Core.Proof.inline (.fixed (W.g ω)) ((p ω).via Core.Proof.swap)), fun E => by
    rw [Env.Pr, Env.law_sample_seq]; simp only [chanceBy, law_left (.fixed _), Core.Proof.law_inline]⟩

omit [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
variable (L : S.Listed) (T : S.Told) [Fintype K] [Nonempty K] (ω : W.Ω) (H : X × V → Y) (k : Fin U → K)
variable (S) in
def vals (e : Fin U × Option X) : V := (S.F (k e.1) e.2).val ω
def witOf (e : Fin U × S.St × S.T.Path) : S.Wit := (S.wit e.2.1 (k e.1) e.2.2).val ω
/-- The real prover. -/
def realP : Fake S U Unit := ⟨fun _ => g, fun i s p u => (fixed g (S.Γ.prove (s, (S.inst s).val ω) (witOf ω k (i, s, p)))).map (·, u)⟩
/-- The simulator whose tests fail, with the list of its proofs. -/
def idealP : Fake S U (T.τ × List (Fin U × S.St × S.T.Path)) :=
  ⟨fun u z => Hop.eval g (T.ask (fun _ => none) u.1 z), fun i s p u =>
    (fixed g (T.simulate (s, (S.inst s).val ω) u.1)).map fun r => (r.1, r.2, u.2 ++ [(i, s, p)])⟩
abbrev Kept := {l : List (Fin U × S.St × S.T.Path) // ∀ e ∈ l, S.key (witOf ω k e) = k e.1}
/-- The simulator with true tests. -/
def testP : Fake S U (T.τ × Kept (S := S) ω k) :=
  ⟨fun u z => Hop.eval g (T.ask (fun t => (u.2.1.map (witOf ω k))[t.1]?.filter fun w => decide (S.Γ.secret w = t.2)) u.1 z), fun i s p u =>
    if h : S.key (witOf ω k (i, s, p)) = k i then (fixed g (T.simulate (s, (S.inst s).val ω) u.1)).map fun r =>
      (r.1, r.2, ⟨u.2.1 ++ [(i, s, p)], by simpa [or_imp, forall_and, h] using fun a b c => u.2.2 (a, b, c)⟩) else .pure (none, u)⟩
omit [Fintype K] [Nonempty K] in
theorem ask_noDraw (hT : T.Lifts) (t u z) : NoDraw (T.ask t u z) := noDraw_of (hT u z).1 fun | .inl _ => fun _ => trivial | .inr _ => trivial
omit [Fintype K] [Nonempty K] in
theorem honest {i l g' x m} (e : vals S ω k (i, none) ∈ l) (e' : L.ring l = some g') :
    let s : S.St := ⟨(S.T.root g').val ω, x, m, vals S ω k (i, some x)⟩; let p := (L.path l (vals S ω k (i, none))).val ω
    S.rel (s, (S.inst s).val ω) (witOf ω k (i, s, p)) ∧ S.key (witOf ω k (i, s, p)) = k i :=
  S.complete ω _ _ _ (L.finds ω l g' _ e' e) rfl
omit [Fintype K] [Nonempty K] in
theorem fixed_full (s : S.St) : fixed (Math.join (Math.join (W.g ω) H) g) (S.full (RG := Outs X V Y) s) = .pure (s, (S.inst s).val ω) := by
  rw [Scheme.full, Math.fixed_map, fixed_up, fixed_up, Calc.runs, PMF.pure_map]

theorem asker_real : Backs L (realP g ω k) ω (S.asking U Y) (through (Math.join (Math.join (W.g ω) H) g) S.proving) (fun u => (k, u))
    (vals S ω k) H := by
  have o (c) : lawWith (through (Math.join (Math.join (W.g ω) H) g) S.proving) (wanted (Y := Y) (I := S.Wit) c) () = .pure (tab ω g H c, ()) := by
    rcases c with (z | z) | a <;> exact (lawWith_call ..).trans (PMF.pure_map ..)
  refine ⟨fun _ => o, fun _ e => calc_at ω (fun z => o (.inl (.inl z))) _, fun i l g' x m t e e' => ?_⟩
  simp only [asking, lawWith_seq, calc_at ω fun z => o (.inl (.inl z)), PMF.pure_bind, lawWith_map, lawWith_call, through, proving,
    Math.fixed_seq, fixed_full, realP, PMF.map_comp]
  erw [if_pos (honest L ω k e e').1, fixed_own]; rfl
theorem asker_test (hT : T.Lifts) : Backs L (testP g T ω k) ω (S.asking U Y)
    (fun x s => fixed (Math.join (Math.join (W.g ω) H) g) (T.host x s)) (fun u => (k, u.1, u.2.1.map (witOf ω k))) (vals S ω k) H := by
  have o (u : T.τ × Kept (S := S) ω k) (c) : lawWith (fun x s => fixed (Math.join (Math.join (W.g ω) H) g) (T.host x s))
      (wanted (Y := Y) (I := S.Wit) c) (u.1, u.2.1.map (witOf ω k)) = .pure (tab ω ((testP g T ω k).ask u) H c, u.1, u.2.1.map (witOf ω k)) := by
    rcases c with (z | z) | a <;> refine (lawWith_call ..).trans ?_
    · rfl
    · simp only [Told.host, Math.fixed_map, fixed_own, Hop.fixed_eval g (ask_noDraw T hT ..), PMF.pure_map]; rfl
    · rfl
  refine ⟨o, fun u e => calc_at ω (fun z => o u (.inl (.inl z))) _, fun i l g' x m t e e' => ?_⟩
  simp only [asking, lawWith_seq, calc_at ω fun z => o t (.inl (.inl z)), PMF.pure_bind, lawWith_map, lawWith_call]
  simp only [Told.host, PMF.pure_bind, Math.fixed_seq, fixed_full, testP, dif_pos (honest L ω k e e').2, PMF.map_comp]
  erw [if_pos (honest L ω k e e').1, Math.fixed_map, fixed_own, PMF.map_comp]
  congr 1; funext r; simp [witOf]
/-- The table under a teller. -/
def tellTab (f : Fin U × Option X → V) (t : Fin U × K → Bool) : (c : _) → S.Tells U Y c :=
  Math.join (Math.join (W.g ω) (Math.join g H)) (Math.join f t)
omit [Fintype K] [Nonempty K] in
theorem mean_telling (f t) (D : Teller W (S.Sides Y) U K (Option X) V α) (φ) :
    mean (fixed (Math.join (W.g ω) (Math.join g H)) (telling f t D)) φ = mean (lawWith (steady (tellTab g ω H f t)) D ()) fun r => φ r.1 := by
  rw [telling, fixed_via (f := tellTab g ω H f t) (by rintro (z | e | e) <;> rfl), fixed_still, mean_map]
omit [Fintype K] [Nonempty K] in
theorem law_steady {Z : Type} {V' : Z → Type} (g : (z : Z) → V' z) (p : Prog Z V' α) (u : Unit) :
    lawWith (steady g) p u = (fixed g p).map (·, u) := by
  rw [fixed_still, PMF.map_comp]; exact (PMF.map_id _).symm
omit [Fintype K] [Nonempty K] in
theorem fixed_world (f t) (c : Calc W α) : fixed (tellTab g ω H f t) (world (U := U) c.prog) = .pure (c.val ω) :=
  (fixed_via (fun _ => rfl) _).trans (c.runs ω)
omit [Fintype K] [Nonempty K] in
theorem teller_oracle (hT : T.Lifts) (f t) (u : T.τ × List (Fin U × S.St × S.T.Path)) (t' : ℕ × S.G → Option S.Wit)
    (e : ∀ x, fixed (tellTab g ω H f t) (tested u.2 x) = .pure (t' x)) (c) :
    lawWith (steady (tellTab g ω H f t)) ((T.telling U Y).oracle u c) () = .pure (tab ω (fun z => Hop.eval g (T.ask t' u.1 z)) H c, ()) := by
  rw [law_steady]
  rcases c with (z | z) | a
  · exact PMF.pure_map ..
  · have a := fixed_via (g := tellTab g ω H f t) (f := Math.join g t') (k := fun | .inl z => hashing z | .inr t => tested u.2 t)
      (by rintro (z | x); exacts [rfl, e x]) (T.query u.1 z)
    have b := fixed_via (g := g) (f := Math.join g t') (k := fun | .inl z => call z | .inr p => pure (t' p))
      (by rintro (z | x) <;> rfl) (T.query u.1 z)
    exact (congrArg _ (a.trans (b.symm.trans (Hop.fixed_eval g (ask_noDraw T hT t' u.1 z))))).trans (PMF.pure_map ..)
  · exact PMF.pure_map ..
omit [Fintype K] [Nonempty K] in
theorem teller_prove (f t i s p) (u : T.τ × List (Fin U × S.St × S.T.Path)) :
    lawWith (steady (tellTab g ω H f t)) ((T.telling U Y).prove i s p u) () = ((idealP g T ω).sim i s p u).map (·, ()) := by
  rw [law_steady]
  simp only [Told.telling, Math.fixed_seq, fixed_world, PMF.pure_bind, Math.fixed_map]
  rw [fixed_via (f := g) fun _ => rfl]; rfl
theorem teller_test (hT : T.Lifts) : Backs L (testP g T ω k) ω (T.telling U Y)
    (steady (tellTab g ω H (vals S ω k) fun p => decide (k p.1 = p.2))) (fun u => ((u.1, u.2.1), ())) (vals S ω k) H := by
  refine ⟨fun u => teller_oracle g T ω H hT _ _ (u.1, u.2.1) _ fun x => ?_, fun u e => lawWith_call .., fun i l g' x m t e e' => ?_⟩
  · simp only [tested, List.getElem?_map]
    rcases e : u.2.1[x.1]? with _ | y
    · rfl
    · have ky := u.2.2 y (List.mem_of_getElem? e)
      simp only [Option.elim, Math.fixed_seq, Math.fixed_call, PMF.pure_bind, tellTab, Math.join, Option.map_some]
      by_cases c : k y.1 = S.keyOf x.2
      · rw [decide_eq_true c, if_pos rfl, Math.fixed_map]
        erw [fixed_world, PMF.pure_map, ← c]; rfl
      · rw [decide_eq_false c, if_neg nofun, Option.filter_some_neg]; · rfl
        simp only [decide_eq_false_iff_not]
        exact fun s => c (by rw [← s, S.guessed, ky])
  · refine (teller_prove g T ω H _ _ _ _ _ (t.1, t.2.1)).trans ?_
    simp only [testP, idealP, dif_pos (honest L ω k e e').2, PMF.map_comp]; rfl
theorem teller_ideal (hT : T.Lifts) (f) : Backs L (idealP g T ω) ω (T.telling U Y)
    (steady (tellTab g ω H f fun _ => false)) (fun u => (u, ())) f H := by
  refine ⟨fun u => teller_oracle g T ω H hT _ _ u _ fun x => ?_, fun u e => lawWith_call .., fun i l g' x m t e e' =>
    teller_prove g T ω H _ _ _ _ _ t⟩
  simp only [tested]
  cases u.2[x.1]? <;> rfl
variable [Fintype X] [Fintype V] [Nonempty V] in
theorem liar_ideal (hT : T.Lifts) (f) : Backs L (idealP g T ω) ω (S.lying U Y)
    (fun x s => fixed (Math.join (Math.join (W.g ω) H) g) (T.bare x s)) (fun u => (f, u.1, (u.2.map (·.2.1)).reverse)) f H := by
  refine ⟨fun u c => ?_, fun u e => rfl, fun i l g' x m t e e' => ?_⟩
  · rcases c with (z | z) | a <;> refine (lawWith_call ..).trans ?_
    · rfl
    · simp only [Told.bare, Math.fixed_map, fixed_own, Hop.fixed_eval g (ask_noDraw T hT ..), PMF.pure_map]; rfl
    · rfl
  · simp only [lying, lawWith_map, lawWith_call, Told.bare, Math.fixed_seq, fixed_full, PMF.pure_bind, Math.fixed_map, fixed_own,
      idealP, PMF.map_comp]
    congr 1; funext r; simp
end Vrf.Ring.QHonest
