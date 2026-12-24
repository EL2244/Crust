import Vrf.Vole.Sound.Proof.Extract
import Vrf.Vole.Count.Main
/-! # Soundness with short commitments: the points rest on all hashes under the salt -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Gadget Shape Rounds Function Nizk Fintype
open scoped ENNReal
theorem look_val {Z α : Type} {V : Z → Type} {T : Table V} {g} (x : Extends g T) {p : Prog Z V α} (n : NoDraw p)
    (h : p.Calls (fun z => decide (T z = none)) 0) : look T p = some (val g p) := by
  induction p with
  | ret b => rfl
  | draw => exact n.elim
  | ask z k ih =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (show T z ≠ none by simpa using h.1)
    show (T z).bind _ = some (val g (k (g z)))
    rw [hv, x z v hv]; exact ih v (n v) (by simpa using h.2 v)
/-- Nothing is accepted where nothing is checked. -/
theorem no_check {G Z S W P K α σ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {N : System rel V P K} {w}
    {h : (c : G ⊕ Z) → σ → PMF (Two RG V c × σ)} {o : Try G Z S P → Bool} (ho : ∀ s π, o (.check s π) = true)
    {X : Trier RG V S W P K α} (c : Law.Calls o X 0) :
    ∀ t u, ¬ t.lied → ∀ r ∈ (lawWith h (X.serve (N.idealHost w) t) u).support, ¬ r.1.2.lied := by
  induction X with
  | ret a => intro t u n r hr; rw [mem_lawWith_pure.1 hr]; exact n
  | draw l k ih =>
    intro t u n r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (c b hb) t u n r hr
  | ask x k ih =>
    intro t u n r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    refine ih y.1.1 (by simpa using c.2 _) _ _ ?_ r hr
    have st := lawWith_leaves (N.step w x t) u y hy
    cases x with
    | other => rwa [show y.1.2 = t from st]
    | hash => exact st.2.2.1 ▸ n
    | simulate => exact st.2.2.1 ▸ n
    | check => simpa [ho] using c.1
    | guesses => rwa [show y.1 = _ from st]

variable {F : LeanForm} {μ : Ending F.X}
def under (σ : F.z.Salt) : Pt F.R F.X → Prop | .node σ' .. | .leaf σ' .. | .label σ' .. => σ' = σ | _ => False
theorem finite_under (σ : F.z.Salt) : {u | under σ u}.Finite :=
  (Count.finite_tree.union (Set.finite_range fun x : F.X.Tag × F.G.E × Bits F.Head => Pt.label σ x.1 x.2.1 x.2.2)).subset fun u h => by
    cases u <;> first | exact .inl rfl | (cases h; exact .inr ⟨(_, _, _), rfl⟩) | cases h
instance (σ : F.z.Salt) : Fintype {u // under σ u} := (finite_under σ).fintype
variable (x : Fin F.G.τ → ℝ) (M : ℝ)
abbrev Spoilt (g : (z : Pt F.R F.X) → z.Ans) (y : F.z.Salt × F.G.Leaves F.Com) : Prop := Count.Spoilt x 64 (2 ^ (-6 : ℤ)) g y
variable (F) in
def counting (μ : Ending F.X := .plain) : Kit F.R F.X μ where
  sa := F.sa
  hs := M ≤ card F.z.Salt
  lc := False
  extra σ _ := (finite_under σ).toFinset.toList
  P T σ f := if Spoilt x (fill T) (σ, f.1) then ∅ else Count.pointSet (F.opsAt μ) (fill T) σ f
  cap _ := True
variable {x M} {g g' : (z : Pt F.R F.X) → z.Ans} {T : Tb F.R F.X}
theorem spoilt_congr {y} (h : ∀ u, under y.1 u → g u = g' u) : Spoilt x g y ↔ Spoilt x g' y := by
  have a : Count.nodes g y.1 = Count.nodes g' y.1 := by
    funext i n p s; unfold Count.nodes; split
    exacts [h _ rfl, rfl]
  have b : Count.leafCom g y.1 = Count.leafCom g' y.1 := by funext i j s; exact congrArg Prod.fst (h (.leaf y.1 i j s) rfl)
  simp only [Spoilt, Count.Spoilt, Count.BadSalt, Count.Twinned, a, b]
theorem known_under (rd : (counting F x M μ).Ready T) {y : Hd F.R F.X} (k : T y.pt ≠ none) (u) (h : under y.σ u) : T u ≠ none :=
  rd _ k u (List.mem_append_left _ (by simpa [counting] using h))
variable (pl : Plain F.ops.T)
include pl
theorem counting_fine (h0 : ∀ i, 0 ≤ x i) (hM : 0 < M) (n : F.z.binds ∨ F.sa.Room M) (hD : M ≤ card F.z.D) (μ : Ending F.X := .plain) :
    (counting F x M μ).Fine (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) 0 (1 / M) where
  named := named_of n id
  side σ f z m := by
    have : under σ z := by simpa [counting] using m
    cases z <;> first | exact this.elim | trivial | exact id
  few T σ f := by
    simp only [counting]; split
    · simp only [Set.ncard_empty, Nat.cast_zero]; exact Finset.prod_nonneg fun i _ => by have := h0 i; positivity
    · exact Count.fewPoints _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›
  cap _ _ _ := id
  salts h := one_div_le_one_div_of_le hM h
  digests := one_div_le_one_div_of_le hM hD
  coms := False.elim
  still T z rd hz := (chance_none fun T' m a => a.2 fun y k => by
    have e : ∀ u, under y.σ u → fill T' u = fill T u := fun u h => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (known_under rd k u h)
      rw [fill, fill, hv, (mem_reveal m).1 _ _ hv]
    simp only [counting, spoilt_congr (y := (y.σ, y.f.1)) e]
    congr 1; ext p
    refine exists_congr fun π => and_congr_right fun _ => ?_
    erw [val_same (o := fun u => decide ¬ under y.σ u) (fun u h => e u (not_not.1 (of_decide_eq_false h)))
      (recover_only (κ := counting F x M μ) pl (fun _ _ => by simp [under]) (fun _ _ _ => by simp [under]) (fun _ _ _ => by simp [under]) π)]
    rfl).le
omit pl
variable (x) in
/-- Reads the hashes under a salt, and tests the commitments. -/
def spoiltAt (y : F.z.Salt × F.G.Leaves F.Com) : Run F.X F.R Prop :=
  (fun v => Spoilt x (fun u => if h : under y.1 u then v ⟨u, h⟩ else Classical.arbitrary _) y) <$>
    allD fun u : {u // under y.1 u} => at' u.1
theorem noDraw_spoiltAt (y) : NoDraw (spoiltAt x y) := noDraw_map _ (noDraw_allD fun _ => noDraw_call _)
theorem val_spoiltAt (y) : val g (spoiltAt x y) ↔ Spoilt x g y := by
  rw [spoiltAt, val_map, val_allD]; exact spoilt_congr fun u h => dif_pos h
variable {St W K : Type} (U : Outer (S := F.S) F.R St W K)
/-- The log holds an accepted run for a statement with no witness, with this salt and these commitments. -/
def Lie (T : Tb F.R F.X) (y : F.z.Salt × F.G.Leaves F.Com) (μ : Ending F.X := .plain) : Prop := ∃ s π f q, (¬ ∃ w, U.rel s w) ∧ U.fits s π.later.m1 ∧
  Can T (μ.verify (F.opsAt μ) (U.st s) π) true ∧ Can T ((F.opsAt μ).salt (U.st s) π.sent) y.1 ∧
  Can T ((F.opsAt μ).recover y.1 π) (some (f, q)) ∧ y.2 = f.1
def see (T : Tb F.R F.X) (μ : Ending F.X := .plain) : F.z.Salt × F.G.Leaves F.Com :=
  if h : ∃ y, Lie U T y μ then h.choose else Classical.arbitrary _
variable {U} {ε : ℝ} {D : F.R.Doom ε}
include pl in
theorem lie_spoilt_at (ok : μ.Ok (S := F.S) F.R) (inj : Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (dm : U.Dooms D) (rd : (counting F x M μ).Ready T)
    (nl : ¬ (counting F x M μ).Luck T D) {y} (l : Lie U T y μ) : look T (spoiltAt x y) = some True := by
  obtain ⟨σ, c⟩ := y
  obtain ⟨s, π, f, q, no, fit, a, b₁, b₂, rfl⟩ := l
  obtain ⟨σ', f', q', a₁, a₂, h0, a₃⟩ := accepted (κ := counting F x M μ) (D := D) a
  have e := fill_ext T
  cases (b₁.val (noDraw_salt (κ := counting F x M μ) ..) e).symm.trans (a₁.val (noDraw_salt ..) e)
  have v := b₂.val (noDraw_recover (κ := counting F x M μ) pl ..) e
  cases v.symm.trans (a₂.val (noDraw_recover pl ..) e)
  obtain ⟨i, -, k⟩ := a₃ _ e
  rw [look_val e (noDraw_spoiltAt _) (Prog.Calls.map (by
    simpa [at'] using calls_allD (a := 0) fun u : {u // under σ u} =>
      .call_zero (o := fun z => decide (T z = none)) (x := u.1) (by simpa using known_under rd (Kit.known i) _ u.2) 0))]
  refine congrArg _ (eq_true ((val_spoiltAt _).2 (by_contra fun ns => nl (k ok (fun _ => rd) (by_contra fun n => ?_)))))
  exact (Chain.not_luckyOn (P := (counting F x M μ).P T σ f) inj gr (μ.wide ok inj)
    (by simp only [counting, if_neg ns]; exact ⟨π, rfl, v⟩) h0 n).2.2.2.2 (dm s no _ _ fit _ _)
include pl in
theorem lie_spoilt (inj : Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (dm : U.Dooms D) (rd : (counting F x M).Ready T)
    (nl : ¬ (counting F x M).Luck T D) {y} (l : Lie U T y) : look T (spoiltAt x y) = some True :=
  lie_spoilt_at (μ := .plain) pl trivial inj gr dm rd nl l
include pl in
/-- Soundness, for any simulator that programs the ends of its own chains alone. -/
theorem sound_at (fine : μ.Ok (S := F.S) F.R) {Γ : System U.rel _ (Proof (F.opsAt μ)) K} (sp : Spec (counting F x M μ) _ _ F.co U Γ) {t np nv ns nv' ns'} (law : Γ.Lawful t np nv ns)
    (hs : ∀ s u, Law.Calls isChal (Γ.simulate s u) ns') (hv : ∀ s π, Law.Calls isChal (Γ.verify s π) nv')
    (inj : Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (dm : U.Dooms D) (hH : card F.Head = 128) (hC : 2 ^ 136 ≤ card F.Com)
    (hτ : F.G.τ ≤ 32) (hx : ∀ i, F.G.n i < 64 ∧ Count.Cap (2 ^ (F.G.n i + 1)) (card F.Com) (x i))
    (hM : 0 < M) (nm : F.z.binds ∨ F.sa.Room M) (hD : M ≤ card F.z.D) :
    Γ.SimSound Pt.law fun q n m => let N : ℝ := q + n * ns + m * nv; if m = 0 then 0 else
      (q + n * ns' + m * nv') * roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + 6 * N ^ 2 / M + (N + 1) / 2 ^ 134 := by
  intro G α RG E Y q n m fit
  simp only
  split
  · subst m
    refine le_of_eq ?_
    rw [System.simSound, Env.Pr, Env.law_map, ← mean_ind_true, mean_map, (mean_ind_eq_zero _ _).2, ENNReal.toReal_zero]
    intro r hr
    obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact no_check (fun _ _ => rfl) fit.2.2 _ u id y hy
  have k := counting_fine pl (fun i => le_trans (by positivity) (hx i).2.1.le) hM nm hD μ
  have he := roundErr_nonneg F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε
  have ok := k.ok (D := D) shares (by positivity) he
  have calls := law.ideal_calls true fit.blind
  rw [System.simSound, ← System.watch_lied]
  refine (pr_le_mark_add ok (fun r => spoiltAt x (see U (table r.2.log) μ))
    (k.marked shares (by positivity) he le_rfl calls (ideal_marked hs hv fit.blind))
    fun u r hr a => ?_).trans (add_le_add (le_of_eq ?_) ?_)
  · have tr := sp.traced (D := D) law (Q := fun L _ => ∃ y, Lie U (table L) y μ) (Q' := fun _ _ => True)
      (fun _ _ _ _ g _ => ⟨fun ⟨y, s, π, f, q, a, b, c, d, e, h⟩ => ⟨y, s, π, f, q, a, b, c.mono g, d.mono g, e.mono g, h⟩, id⟩)
      (fun L T s π c no => by
        obtain ⟨f, r⟩ := sp.checked pl k.named c
        obtain ⟨σ, f', q, a, b, -⟩ := accepted (D := D) (Can.of_look r)
        exact ⟨(σ, f'.1), s, π, f', q, no, f, .of_look r, a, b, rfl⟩) fun _ _ _ _ _ _ => trivial
    have h := traced ok.self ok.closed tr (Sys.good_start ok) _ u r hr
    refine or_iff_not_imp_left.2 fun nm => ?_
    have l := (h.lied a).resolve_left nm
    obtain ⟨s, π, f, q, a, b, c, d, e, i⟩ := l.choose_spec
    have g := h.tied.grows
    rw [see, dif_pos l]
    exact lie_spoilt_at pl fine inj gr dm h.good.1 (fun w => (h.good.2 nm).1 ⟨trivial, w⟩) ⟨s, π, f, q, a, b, c.mono g, d.mono g, e.mono g, i⟩
  · simp only [bound]; push_cast; rw [show roundErr F.S F.X.sizes = roundErr F.S F.z from rfl]; ring
  · refine ((Count.inRom _ _ _ _ _ _ _ _ _ _ (fun r : α × Γ.State => see U (table r.2.log) μ) x _ hH hC hτ hx fun g y h =>
      (val_spoiltAt _).1 (((mem_fixed_val g (noDraw_spoiltAt _)).1 h) ▸ trivial)).2 _ _ E _ _ (calls_less calls (by rintro (_ | _) h <;> first | rfl | cases h))).trans (le_of_eq ?_)
    push_cast; ring
include pl in
theorem sound {Γ : System U.rel _ (Proof F.ops) K} (sp : Spec (counting F x M) _ _ F.co U Γ) {t np nv ns nv' ns'} (law : Γ.Lawful t np nv ns)
    (hs : ∀ s u, Law.Calls isChal (Γ.simulate s u) ns') (hv : ∀ s π, Law.Calls isChal (Γ.verify s π) nv')
    (inj : Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (dm : U.Dooms D) (hH : card F.Head = 128) (hC : 2 ^ 136 ≤ card F.Com)
    (hτ : F.G.τ ≤ 32) (hx : ∀ i, F.G.n i < 64 ∧ Count.Cap (2 ^ (F.G.n i + 1)) (card F.Com) (x i))
    (hM : 0 < M) (nm : F.z.binds ∨ F.sa.Room M) (hD : M ≤ card F.z.D) :
    Γ.SimSound Pt.law fun q n m => let N : ℝ := q + n * ns + m * nv; if m = 0 then 0 else
      (q + n * ns' + m * nv') * roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + 6 * N ^ 2 / M + (N + 1) / 2 ^ 134 :=
  sound_at (μ := .plain) pl trivial sp law hs hv inj gr dm hH hC hτ hx hM nm hD
end Vrf.Vole.Sound
