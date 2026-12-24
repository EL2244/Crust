import Vrf.Symmetric.AesSum.Proof.Close
import Vrf.Symmetric.AesSum.Statement.Keyed
/-! # Tests of keys: the games on fixed tables -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {α : Type}

abbrev Plays (C : Setting) := Prog (C.Call ⊕ C.keyed.tested.Ask) (Two C.Ans C.keyed.tested.Reply)
/-- Tests are answered by programs on the oracles, and all else is passed on. -/
def pass (T : C.K → Prog C.Call C.Ans (Option C.K)) : (x : C.Call ⊕ C.keyed.tested.Ask) →
    Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) (Two C.Ans C.keyed.tested.Reply x)
  | .inl x => left (call x)
  | .inr (.output x) => right (call (R := C.values.Reply) (.output x))
  | .inr (.act a) => a.elim
  | .inr (.peek g) => left (T g)
/-- The test by the cipher, and its answer on the tables. -/
def check (pk : C.PK) (g : C.K) : Prog C.Call C.Ans (Option C.K) :=
  (fun y => if y = pk.2 then some g else none) <$> C.pair call (C.aes g) pk.1
def fit (G : (x : C.Call) → C.Ans x) (pk : C.PK) (g : C.K) : Option C.K :=
  if C.keyOf G pk.1 (C.cipher G g) = pk.2 then some g else none
/-- The player against the owner with no tests. -/
def tester (B : C.keyed.tested.Player α) : C.values.Player α := fun pk => (B pk).via (pass (check pk))
def refuser (B : C.keyed.tested.Player α) : C.values.Player α := fun pk => (B pk).via (pass fun _ => pure none)
/-- The player on the tables, with the answers t to tests. -/
def seen (G : (x : C.Call) → C.Ans x) (t : C.K → Option C.K) (p : C.Plays α) : Prog C.values.Ask C.values.Reply α :=
  (p.via (pass fun g => pure (t g))).via (strip G)
theorem strip_left {M : Type} {RM : M → Type} {p : Prog C.Call C.Ans α} (h : NoDraw p) :
    (left p).via (strip (RM := RM) G) = pure (Hop.eval G p) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem via_twice {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → Prog Q' R' (R x))
    (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) : (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact (Hop.via_bind g (h x) _).trans (congrArg ((h x).via g).bind (funext ih))
theorem noDraw_check (pk : C.PK) (g) : NoDraw (check pk g) := by
  have a (x) : NoDraw (C.aes g x) := Hop.noDraw_via (C.plain.1 g x) fun _ => Hop.noDraw_call _
  exact Hop.noDraw_bind (Hop.noDraw_bind (Hop.noDraw_via (Hop.noDraw_via (C.plain.2 _) fun _ => Hop.noDraw_call _)
    fun _ => Hop.noDraw_call _) fun _ => Hop.noDraw_bind (a _) fun _ => Hop.noDraw_bind (a _) fun _ => trivial) fun _ => trivial
theorem strip_tester (B : C.keyed.tested.Player α) (pk) : (tester B pk).via (strip G) = seen G (fit G pk) (B pk) := by
  rw [tester, seen, via_twice, via_twice]
  congr 1; funext x
  rcases x with x | x | a | g
  exacts [rfl, rfl, a.elim, by
    refine (strip_left (noDraw_check pk g)).trans (congrArg pure ?_)
    have := (Hop.fixed_eval G (noDraw_check pk g)).symm.trans
      (fixed_map_pure (fixed_pair (fun _ => rfl) (C.fixed_aes G g) pk.1) _)
    exact (PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_pure_iff _ _).2 rfl)]
/-- The real answers, with tests. -/
def givesT (G : (x : C.Call) → C.Ans x) (pk : C.PK) (f : C.X → C.X) (t : C.K → Option C.K) :
    (c : C.keyed.tested.Ask) → C.keyed.tested.Reply c
  | .output x => some (C.val G f pk x)
  | .act a => a.elim
  | .peek g => t g
theorem fixed_seen (pk f t) (p : C.Plays α) : fixed (givesT G pk f t) (p.via (strip G)) = fixed (gives G pk f) (seen G t p) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask c k ih =>
    rcases c with x | x | a | g
    exacts [ih _, ih _, a.elim, ih _]
theorem fixed_prober (B : C.keyed.tested.Player Prop) (f : C.X → C.X) :
    fixed (both G f : (x : C.Call ⊕ C.X) → C.Boxed x) (C.prober.run B ()) =
      fixed (both G f : (x : C.Call ⊕ C.X) → C.Boxed x) (C.teller.run (tester B) ()) := by
  rw [fixed_teller]
  refine (fixed_code C.prober _ (fun s => (s, C.keyOf G s f)) (fun s _ => ((s, C.keyOf G s f), C.root G s))
    (fun s _ => givesT G (s, C.keyOf G s f) f (fit G (s, C.keyOf G s f))) (fun _ => Prod.fst) ?_ (fun _ _ _ => rfl) (fun s => ?_)
    (fun _ _ _ => rfl) B).trans (congrArg _ (funext fun s => (run_blind _ _ _).trans ?_))
  · simp only [prober, fixed_sample, Hop.fixed_bind, fixed_via fixed_up, fixed_root, fixed_box, PMF.pure_bind, Hop.fixed_pure]; rfl
  · rintro (x | a | g) l
    · exact fixed_map_pure (fixed_value fixed_up fixed_box _ _) _
    · exact a.elim
    · refine fixed_map_pure ?_ _
      simp only [Hop.fixed_bind, fixed_via fixed_up, fixed_aes, PMF.pure_bind, Hop.fixed_pure]; rfl
  · rw [strip_tester]; exact fixed_seen ..
theorem fixed_tested (B : C.keyed.tested.Player Prop) : fixed G (C.keyed.tested.bare.run B ()) =
    (unif (C.K × C.Seed)).bind fun z => let pk := (z.2, C.keyOf G z.2 (C.cipher G z.1))
      fixed (gives G pk (C.cipher G z.1)) (seen G (fun g => if g = z.1 then some z.1 else none) (B pk)) := by
  have hu (x) : fixed G (call x) = .pure (G x) := rfl
  refine (fixed_code C.keyed.tested.bare (unif (C.K × C.Seed)) (fun z : C.K × C.Seed => (z.2, C.keyOf G z.2 (C.cipher G z.1)))
    (fun z _ => ((z.2, C.keyOf G z.2 (C.cipher G z.1)), z.1))
    (fun z _ => givesT G (z.2, C.keyOf G z.2 (C.cipher G z.1)) (C.cipher G z.1) fun g => if g = z.1 then some z.1 else none)
    (fun _ => Prod.fst) ?_ (fun _ _ _ => rfl) (fun s => ?_) (fun _ _ _ => rfl) B).trans
    (congrArg _ (funext fun s => (run_blind _ _ _).trans (fixed_seen ..)))
  · refine (Hop.fixed_map _ _ _).trans ?_
    simp only [fixed_sample, Hop.fixed_bind, fixed_pair hu (C.fixed_aes G _), PMF.pure_bind, Hop.fixed_pure, unif_prod]
    refine ext_mean fun φ => (mean_map _ _ _).trans ?_
    simp only [mean_map, mean_bind, mean_pure]; rfl
  · rintro (x | a | g) l
    exacts [fixed_map_pure (fixed_map_pure (fixed_value hu (C.fixed_aes G _) _ _) _) _, a.elim, rfl]
theorem blank_eq (B : C.keyed.tested.Player Prop) : ((C.keyed.blank (unif C.PK)).game fun _ => unif C.X).run B () =
    (C.sim.game fun _ => unif C.X).run (refuser B) () := by
  have one (p : C.Plays Prop) : p.serve ((C.keyed.blank (unif C.PK)).game fun _ => unif C.X).host ((), []) =
      (p.via (pass fun _ => pure none)).serve (C.sim.game fun _ => unif C.X).host ((), []) := by
    induction p with
    | ret a => rfl
    | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
    | ask c k ih =>
      rcases c with x | x | a | g
      exacts [congrArg (Prog.ask _) (funext fun r => ih r), congrArg (Prog.ask _) (funext fun r => ih (some r)), a.elim, ih none]
  have e : ((C.keyed.blank (unif C.PK)).game fun _ => unif C.X).ν = (C.sim.game fun _ => unif C.X).ν :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  exact congrArg₂ aside e (congrArg (Prog.draw (unif C.PK)) (funext fun pk => congrArg (· >>= fun r : Prop × _ => pure r.1) (one (B pk))))
/-- Another key fits. -/
def other : Prog C.Call C.Ans Prop := do
  let y ← C.values.start
  anyOf Finset.univ.toList fun g => (g ≠ y.2 ∧ · = y.1.2) <$> C.pair call (C.aes g) y.1.1
theorem fixed_other : fixed G C.other = (unif (C.K × C.Seed)).map fun z =>
    ∃ g, g ≠ z.1 ∧ C.keyOf G z.2 (C.cipher G g) = C.keyOf G z.2 (C.cipher G z.1) := by
  have hu (x) : fixed G (call x) = .pure (G x) := rfl
  have e (y : C.PK × C.K) := fixed_anyOf (G := G) (f := fun g => (g ≠ y.2 ∧ · = y.1.2) <$> C.pair call (C.aes g) y.1.1)
    (fun g => fixed_map_pure (fixed_pair hu (C.fixed_aes G g) _) _) Finset.univ.toList
  simp only [other, Hop.fixed_bind, e]
  simp only [fixed_sample, fixed_pair hu (C.fixed_aes G _), PMF.pure_bind, Hop.fixed_pure, unif_prod]
  refine ext_mean fun φ => ?_
  simp [mean_map, mean_bind, mean_pure]
theorem real_near (B : C.keyed.tested.Player Prop) (φ : Prop → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1) :
    mean (fixed G (C.keyed.tested.bare.run B ())) φ ≤ mean (fixed G (C.values.bare.run (tester B) ())) φ + mean (fixed G C.other) ind := by
  rw [fixed_tested, fixed_bare, fixed_real, fixed_other, mean_map, mean_bind]
  simp only [fixed_teller, strip_tester, mean_bind]
  rw [← mean_unif_prod (fun z : C.K × C.Seed => mean (fixed (gives G (z.2, C.keyOf G z.2 (C.cipher G z.1)) (C.cipher G z.1))
    (seen G (fit G (z.2, C.keyOf G z.2 (C.cipher G z.1))) (B (z.2, C.keyOf G z.2 (C.cipher G z.1))))) φ), ← mean_add]
  refine mean_mono _ fun z _ => ?_
  by_cases o : ∃ g, g ≠ z.1 ∧ C.keyOf G z.2 (C.cipher G g) = C.keyOf G z.2 (C.cipher G z.1)
  · rw [ind_pos o]; exact (mean_le_one _ h1).trans le_add_self
  · have : fit G (z.2, C.keyOf G z.2 (C.cipher G z.1)) = fun g => if g = z.1 then some z.1 else none := funext fun g => by
      by_cases e : g = z.1
      · simp [fit, e]
      · rw [fit, if_neg e, if_neg fun h => o ⟨g, e, h⟩]
    rw [this]; exact le_self_add
theorem ideal_near (B : C.keyed.tested.Player Prop) (φ : Prop → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1) :
    mean (fixed G ((C.sim.game fun _ => unif C.X).run (refuser B) ())) φ ≤
      mean (fixed G ((C.sim.game fun _ => unif C.X).run (tester B) ())) φ + Fintype.card C.K / (Fintype.card C.X : ℝ≥0∞) ^ 2 := by
  rw [fixed_sim, fixed_sim, mean_bind, mean_bind]
  refine le_trans (mean_mono _ fun pk _ => ?_) ((mean_add _ _ fun pk : C.PK =>
    ind (∃ g ∈ Finset.univ, C.keyOf G pk.1 (C.cipher G g) = pk.2)).le.trans (add_le_add_right ?_ _))
  · by_cases o : ∃ g ∈ Finset.univ, C.keyOf G pk.1 (C.cipher G g) = pk.2
    · rw [ind_pos o]; exact (mean_le_one _ h1).trans le_add_self
    · have : fit G pk = fun _ => none := funext fun g => if_neg fun h => o ⟨g, Finset.mem_univ _, h⟩
      rw [strip_tester, this]; exact le_self_add
  · rw [mean_unif_prod]
    refine mean_le _ fun s _ => (mean_ind_exists_le Finset.univ _ fun k (y : C.X × C.X) => C.keyOf G s (C.cipher G k) = y).trans ?_
    simp only [eq_comm (b := _), mean_ind_eq, unif_apply]
    simp [div_eq_mul_inv, sq]
end Setting
end Vrf.Symmetric.AesSum
