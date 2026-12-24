import Vrf.Vole.Sound.Proof.Spec
import Vrf.Vole.Sound.Lawful
import Vrf.Vole.Count.Proof.Points
/-! # Extraction: commitments are digests, and the points rest on the leaves that are known -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Gadget Shape Rounds Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {μ : Ending X} {T T' : Tb R X}
def fill (T : Tb R X) (z : Pt R X) : z.Ans := (T z).getD (Classical.arbitrary _)
theorem fill_ext (T : Tb R X) : Extends (fill T) T := fun z v h => by simp [fill, h]
/-- A known leaf with the commitment c. -/
def pick (T : Tb R X) (σ : X.Salt) (i) (j : Idx (S.n i)) (c : S.Com) : Option (S.Seed × S.Tape i) :=
  if h : ∃ y : S.Seed × S.Tape i, T (.leaf σ i j y.1) = some y.2 ∧ y.2.1 = c then some h.choose else none
def seeds (T : Tb R X) (σ : X.Salt) (f : S.First) : S.Leaves S.Seed := fun i j => ((pick T σ i j (f.1 i j)).getD (default, default, 0)).1
def tapes (T : Tb R X) (σ : X.Salt) (f : S.First) : S.Tapes := fun i j => ((pick T σ i j (f.1 i j)).getD (default, default, 0)).2
def tagsAt (T : Tb R X) (σ : X.Salt) (f : S.First) (c : S.Chal) : S.Tags :=
  let r := corrected (rows (seeds T σ f) (tapes T σ f) c) f.2.1 c
  tags r fun k => fill T (.label σ (X.tag f.1) k (label r k)) + form k c • f.2.2 k
def isFirst : Pt R X → Prop | .first .. => True | _ => False
def binding (sa : Salting R.St X.Sent X.Salt) (M : ℝ) (N : ℕ) (μ : Ending X := .plain) : Kit R X μ where
  sa := sa
  hs := M ≤ card X.Salt
  lc := True
  extra σ f := (Finset.univ : Finset (S.E × Bits S.Label)).toList.map fun x => .label σ (X.tag f.1) x.1 x.2
  P T σ f := {p | (∀ i j, j ≠ part p.1 i → (pick T σ i j (f.1 i j)).isSome) ∧ p.2 = tagsAt T σ f p.1}
  cap T := {z | isFirst z ∧ T z ≠ none}.encard ≤ N
variable {sa : Salting R.St X.Sent X.Salt} {M : ℝ} {N : ℕ}
local notation "κ₀" => binding sa M N μ
theorem pick_some {σ i j c y} (h : pick T σ i j c = some y) : T (.leaf σ i j y.1) = some y.2 ∧ y.2.1 = c := by
  unfold pick at h; split_ifs at h with k; cases h; exact k.choose_spec
theorem pick_eq (n : ¬ (κ₀).links.Clash T) {σ i j s t} (h : T (.leaf σ i j s) = some t) : pick T σ i j t.1 = some (s, t) := by
  have k : ∃ y : S.Seed × S.Tape i, T (.leaf σ i j y.1) = some y.2 ∧ y.2.1 = t.1 := ⟨(s, t), h, rfl⟩
  rw [pick, dif_pos k]
  obtain ⟨a, b⟩ := k.choose_spec
  generalize k.choose = y at a b
  obtain ⟨s', t'⟩ := y
  cases Kit.same_pt n a h (if_pos trivial) ((if_pos trivial).trans (by rw [show t'.1 = t.1 from b]))
  cases a.symm.trans h; rfl
theorem points_congr {σ f} (a : ∀ i j s t, t.1 = f.1 i j → (T' (.leaf σ i j s) = some t ↔ T (.leaf σ i j s) = some t))
    (b : ∀ k l, T' (.label σ (X.tag f.1) k l) = T (.label σ (X.tag f.1) k l)) : (κ₀).P T' σ f = (κ₀).P T σ f := by
  have p : ∀ i j, pick T' σ i j (f.1 i j) = pick T σ i j (f.1 i j) := fun i j => by
    have : (fun y : S.Seed × S.Tape i => T' (.leaf σ i j y.1) = some y.2 ∧ y.2.1 = f.1 i j) =
      fun y => T (.leaf σ i j y.1) = some y.2 ∧ y.2.1 = f.1 i j := funext fun y => propext (and_congr_left (a i j _ _))
    simp only [pick, this]
  have s : seeds T' σ f = seeds T σ f := by unfold seeds; simp only [p]
  have t : tapes T' σ f = tapes T σ f := by unfold tapes; simp only [p]
  have l (k l) : fill T' (.label σ (X.tag f.1) k l) = fill T (.label σ (X.tag f.1) k l) := by rw [fill, b]; rfl
  simp only [binding, tagsAt, p, l]
  rw [s, t]
theorem leaf_cell {σ i j s} {z : Pt R X} (m : .leaf σ i j s ∈ (κ₀).cell z) : z = .leaf σ i j s := by
  cases z with
  | leaf => exact (List.mem_singleton.1 m).symm
  | _ => simp [Kit.cell, binding] at m
theorem first_cell (z x x' : Pt R X) (m : x ∈ (binding sa M N).cell z) (m' : x' ∈ (binding sa M N).cell z) (a : isFirst x) (a' : isFirst x') : x = x' := by
  cases x <;> first | exact a.elim | skip
  cases x' <;> first | exact a'.elim | skip
  cases z <;> simp_all [Kit.cell, binding]
theorem cap_back (T T' : Tb R X) (g : Grows T T') (c : (κ₀).cap T') : (κ₀).cap T :=
  le_trans (Set.encard_le_encard fun _ h => And.intro h.1 (g.ne_none h.2)) c
theorem binding_fine_at (hM : 0 < M) (n : X.binds ∨ sa.Room M) (hD : M ≤ card X.D) (hC : M ≤ card S.Com) :
    (κ₀).Fine (card S.Chal) (N / M) (1 / M) where
  named := named_of n id
  side σ f z m := by obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; trivial
  few T σ f := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn Prod.fst (fun _ _ => trivial) fun p a p' a' e => Prod.ext e (by rw [a.2, a'.2, e]))
  cap := cap_back
  salts h := one_div_le_one_div_of_le hM h
  digests := one_div_le_one_div_of_le hM hD
  coms _ := one_div_le_one_div_of_le hM hC
  still T z rd hz := by
    have key : ∀ T' ∈ (reveal Pt.law ((κ₀).cell z) T).support, ¬ (κ₀).Still T T' → ∃ σ i j s t, z = .leaf σ i j s ∧
        T' (.leaf σ i j s) = some t ∧ ∃ x : Hd R X, T x.pt ≠ none ∧ ∃ j', t.1 = x.f.1 i j' ∧ j' = j := fun T' m ns => by
      obtain ⟨g, -, out⟩ := mem_reveal m
      by_contra c
      refine ns fun x hx => points_congr (fun i j s t e => ⟨fun a => ?_, g _ _⟩) fun k l => ?_
      · by_cases o : .leaf x.σ i j s ∈ (κ₀).cell z
        · exact (c ⟨_, _, _, _, _, leaf_cell o, a, x, hx, j, e, rfl⟩).elim
        · rwa [← out _ o]
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (rd _ hx (.label x.σ (X.tag x.f.1) k l)
          (List.mem_append_left _ (List.mem_map.2 ⟨(k, l), by simp, rfl⟩)))
        rw [hv, g _ _ hv]
    have h0 : (0 : ℝ) ≤ N / M := by positivity
    by_cases cp : (κ₀).cap T
    swap
    · rw [chance_none]; · exact h0
      exact fun T' m a => cp (cap_back _ _ (mem_reveal m).1 a.1)
    cases z with
    | leaf σ i j s =>
      let B : Set S.Com := (fun z : Pt R X => match z with | .first _ _ f _ => f.1 i j | _ => default) '' {z | isFirst z ∧ T z ≠ none}
      refine le_trans (chance_mono (E' := fun T' => ∃ v, T' (.leaf σ i j s) = some v ∧ v.1 ∈ B) ?_)
        ((chance_first hz [] _).trans (chance_le_of_mean h0 ?_))
      · intro T' m a
        obtain ⟨_, _, _, _, t, e, b, x, hx, _, c, rfl⟩ := key T' m a.2
        cases e; exact ⟨t, b, x.pt, ⟨trivial, hx⟩, c.symm⟩
      refine (mean_unif_prod _).le.trans ?_
      simp only [mean_const]
      refine (mean_unif_set B N ((Set.encard_image_le ..).trans cp)).trans ?_
      rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_natCast]
      exact ENNReal.div_le_div_left (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hC) _
    | _ =>
      rw [chance_none]; · exact h0
      intro T' m a; obtain ⟨_, _, _, _, _, e, -⟩ := key T' m a.2; cases e
theorem binding_fine (hM : 0 < M) (n : X.binds ∨ sa.Room M) (hD : M ≤ card X.D) (hC : M ≤ card S.Com) :
    (binding sa M N).Fine (card S.Chal) (N / M) (1 / M) := binding_fine_at hM n hD hC

variable {Tr : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e : X.Tops ≃ Tr.Tops} {co : Coins X.Key X.Sent}
  {ε : ℝ} {D : R.Doom ε} {St W K : Type} {U : Outer R St W K} {n sh op pa}
local notation "O" => hashed Tr e (Ending.chain R μ) sa co
local notation "F" => hashedFaker (T := Tr) (e := e) (C := Ending.chain R μ) (sa := sa) (co := co) id n sh op pa
theorem mem_points (c : ¬ (κ₀).links.Clash T) {C : X.Chain R} {σ π f q} (h : Can T ((hashed Tr e C sa co).recover σ π) (some (f, q))) :
    (π.later.c, q) ∈ (κ₀).P T σ f := by
  obtain ⟨s, t, a, rfl⟩ := can_recover (κ := κ₀) h (fill_ext T)
  have p i j (n : j ≠ part π.later.c i) : pick T σ i j (f.1 i j) = some (s i j, t i j) := (a i j n).2 ▸ pick_eq c (a i j n).1
  refine ⟨fun i j n => by rw [p i j n]; rfl, ?_⟩
  simp only [tagsAt]
  rw [Count.rows_congr (s := s) (t := t) (s' := seeds T σ f) (t' := tapes T σ f) fun i j n => by simp [seeds, tapes, p i j n]]
theorem seed_at {L} (ti : Tied ((κ₀).game D) L T) (c : ¬ (κ₀).links.Clash T) {σ i j k y} (h : pick T σ i j k = some y)
    {C : X.Chain R} {d n} : (hashedFaker (T := Tr) (e := e) (C := C) (sa := sa) (co := co) d n sh op pa).seed L σ i j k = some y := by
  obtain ⟨a, rfl⟩ := pick_some h
  have m := ti.own _ _ (fun _ => leaf_cell) a
  rcases e : (hashedFaker (T := Tr) (e := e) (C := C) (sa := sa) (co := co) d n sh op pa).seed L σ i j y.2.1 with _ | y'
  · have := List.findSome?_eq_none_iff.1 e _ m
    simp at this
  obtain ⟨⟨z, v⟩, m', e'⟩ := List.exists_of_findSome?_eq_some e
  cases z <;> simp only [reduceCtorEq] at e'
  split_ifs at e' with p p'
  subst p
  obtain ⟨rfl, p, p'⟩ := p'
  cases p; cases e'
  rw [← h, ← p', pick_eq c (ti.inside _ m')]
theorem seed_eq {n L} (ti : Tied ((κ₀).game D) L T) (c : ¬ (κ₀).links.Clash T) {σ i j k y} (h : pick T σ i j k = some y) :
    (hashedFaker (T := Tr) (e := e) (C := digests R X) (sa := sa) (co := co) id n sh op pa).seed L σ i j k = some y := seed_at ti c h
theorem dlookup_ext (L : Log (Pt.Ans (R := R) (X := X))) (b : (z : Pt R X) → z.Ans) : Extends (fun z => (L.dlookup z).getD (b z)) (table L) := by
  intro z v h
  suffices L.dlookup z = table L z by simp [this, h]
  clear h
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨y, w⟩ := x
    by_cases c : z = y
    · subst c; simp
    · rw [List.dlookup_cons_ne _ _ c, table_cons, update_of_ne c, ih]
/-- On a table with no luck, an accepted run gives a witness. -/
theorem yields_at (ok : μ.Ok R) (ready : μ.single → (κ₀).Ready T) (pl : Plain Tr) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean) (rd : U.Reads D) {L s π}
    (ti : Tied ((κ₀).game D) L T) (c : ¬ (κ₀).links.Clash T) (nl : ¬ (κ₀).Luck T D) (fit : U.fits s π.later.m1)
    (r : look (table L) (μ.verify (O) (U.st s) π) = some true) : ∃ w ∈ (((O).candidates (F) L (U.st s) π).filterMap
      fun y => U.read s π.later.m0 y.1 π.later.m1 π.later.msgs y.2).find? (U.rel s), U.rel s w := by
  obtain ⟨σ, f, q, a₁, a₂, h0, a₃⟩ := accepted (κ := κ₀) (D := D) ((Can.of_look r).mono ti.grows)
  obtain ⟨σ', f', q', b₁, b₂, -, b₃⟩ := accepted (κ := κ₀) (D := D) (Can.of_look r)
  have x := fill_ext T
  have x' := dlookup_ext L (F).blank
  cases (a₁.val (noDraw_salt ..) x).symm.trans ((b₁.mono ti.grows).val (noDraw_salt ..) x)
  cases (a₂.val (noDraw_recover pl ..) x).symm.trans ((b₂.mono ti.grows).val (noDraw_recover pl ..) x)
  obtain ⟨i₁, i₂, i₃⟩ := a₃ _ x
  obtain ⟨j₁, j₂, -⟩ := b₃ _ x'
  have e₁ := Option.some.inj (i₁.symm.trans (ti.grows _ _ j₁))
  have e₂ := Option.some.inj (i₂.symm.trans (ti.grows _ _ (e₁ ▸ j₂)))
  obtain ⟨⟨u, v, line, sl⟩, ⟨p, hp, p', hp', ne⟩, qd, hi, nf⟩ :=
    Chain.not_luckyOn (C := Ending.chain R μ) (g := fill T) inj gr (μ.wide ok inj) (mem_points c a₂) h0 fun l => nl (i₃ ok ready l)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
  have str := slopeIsString S (seeds T σ f) (tapes T σ f) f.2.1 p.1 p'.1 _ _ u v inj (by
    rintro y (rfl | rfl)
    exacts [line _ (show (p.1, tagsAt T σ f p.1) ∈ _ from hp.1.2 ▸ hp), line _ (show (p'.1, tagsAt T σ f p'.1) ∈ _ from hp'.1.2 ▸ hp')])
    (sl ▸ bo _ _ _ _ qd hi) k hk
  obtain ⟨w, rw', hw⟩ := rd s _ _ _ π.later.msgs _ _ fit (str ▸ sl ▸ nf)
  have all (j) : (pick T σ k.1.1 j (f.1 _ j)).isSome := by
    by_cases o : j = part p.1 k.1.1
    · refine hp'.1.1 _ j fun o' => hk ?_
      simpa [part, cutAt, spot, join, k.2] using congrFun (o.symm.trans o') k.1.2
    · exact hp.1.1 _ j o
  have sd (j) : (F).seed L σ k.1.1 j (f.1 _ j) = some (seeds T σ f _ j, tapes T σ f _ j) := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all j)
    exact (seed_at ti c hy).trans (by simp [seeds, tapes, hy])
  have cand : (O).candidate (F) L σ f ⟨k.1.1, k.2⟩ = some (groupString (seeds T σ f) (tapes T σ f) f.2.1 ⟨k.1.1, k.2⟩) := by
    unfold Ops.candidate
    erw [dif_pos fun j => by rw [sd j]; rfl]
    simp only [sd, Option.get_some]; rfl
  have mem : w ∈ ((O).candidates (F) L (U.st s) π).filterMap fun y => U.read s π.later.m0 y.1 π.later.m1 π.later.msgs y.2 := by
    refine List.mem_filterMap.2 ⟨(_, _), ?_, rw'⟩
    simp only [Ops.candidates]
    erw [b₁.val (noDraw_salt ..) x', b₂.val (noDraw_recover pl ..) x']
    refine List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), cand⟩, ?_⟩
    rw [e₂]; rfl
  obtain ⟨w', h'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun b => decide (U.rel s b))).2 ⟨w, mem, decide_eq_true hw⟩)
  exact ⟨w', h', of_decide_eq_true (List.find?_some (p := fun b => decide (U.rel s b)) h')⟩
theorem yields {n} (pl : Plain Tr) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean) (rd : U.Reads D) {L s π}
    (ti : Tied ((binding sa M N).game D) L T) (c : ¬ (binding sa M N).links.Clash T) (nl : ¬ (binding sa M N).Luck T D)
    (fit : U.fits s π.later.m1) (r : look (table L) ((hashed Tr e (digests R X) sa co).verify (U.st s) π) = some true) :
    ∃ w ∈ (((hashed Tr e (digests R X) sa co).candidates (hashedFaker id n sh op pa) L (U.st s) π).filterMap
      fun y => U.read s π.later.m0 y.1 π.later.m1 π.later.msgs y.2).find? (U.rel s), U.rel s w :=
  yields_at (μ := .plain) trivial nofun pl inj gr bo rd ti c nl fit r
/-- Extraction, for any simulator that programs the ends of its own chains alone. -/
theorem extracts_at (fine : μ.Ok R) {Γ : System U.rel _ (Proof (O)) K} (sp : ∀ N, Spec (binding sa M N μ) Tr e co U Γ) {t np nv ns nv' ns'} (law : Γ.Lawful t np nv ns)
    (hs : ∀ s u, Law.Calls isChal (Γ.simulate s u) ns') (hv : ∀ s π, Law.Calls isChal (Γ.verify s π) nv')
    (ex : ∀ L s π, Γ.extract L s π = (((O).candidates (F) L (U.st s) π).filterMap
      fun y => U.read s π.later.m0 y.1 π.later.m1 π.later.msgs y.2).find? (U.rel s))
    (pl : Plain Tr) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean) (rd : U.Reads D)
    (hM : 0 < M) (nm : X.binds ∨ sa.Room M) (hD : M ≤ card X.D) (hC : M ≤ card S.Com) :
    Γ.Extracts Pt.law fun q n m => let N : ℝ := q + n * ns + m * nv
      (q + n * ns' + m * nv') * roundErr S X.sizes (card S.Chal) ε + 7 * N ^ 2 / M := by
  intro G α RG E Y q n m fit
  have k := binding_fine_at (μ := μ) (N := q + ns * n + nv * m) hM nm hD hC
  have he := roundErr_nonneg S X.sizes (card S.Chal) ε
  have ok := k.ok (D := D) shares (by positivity) he
  have calls := law.ideal_calls true fit
  refine (pr_le_mark_add ok (fun _ => pure False) (k.marked shares (by positivity) he (by positivity) calls (ideal_marked hs hv fit))
    fun u r hr a => .inl ?_).trans (le_of_eq ?_)
  · have tr := (sp _).traced (D := D) law (Q := fun _ _ => True) (Q' := fun _ T => ¬ (binding sa M (q + ns * n + nv * m) μ).cap T)
      (fun _ _ _ _ _ g => ⟨id, mt (k.cap _ _ g)⟩) (fun _ _ _ _ _ _ => trivial) fun L T s π c no cp => no (by
        obtain ⟨f, r⟩ := (sp _).checked pl k.named c
        erw [ex]; exact yields_at fine (fun _ => c.ready) pl inj gr bo rd c.tied c.clear (fun l => c.open' ⟨cp, l⟩) f r)
    exact ((traced ok.self ok.closed tr (Sys.good_start ok) Y u r hr).failed a).resolve_right
      (not_not.2 (count_run ok.self ok.closed (first_cell (sa := sa) (M := M) (N := 0)) calls u r hr))
  · rw [pr_zero _ (leaves_then (A := Not) fun _ => leaves_own (leaves_pure.2 not_false))]; simp only [bound]; push_cast; ring
theorem extracts {n} {Γ : System U.rel _ (Proof (hashed Tr e (digests R X) sa co)) K} (sp : ∀ N, Spec (binding sa M N) Tr e co U Γ)
    {t np nv ns nv' ns'} (law : Γ.Lawful t np nv ns)
    (hs : ∀ s u, Law.Calls isChal (Γ.simulate s u) ns') (hv : ∀ s π, Law.Calls isChal (Γ.verify s π) nv')
    (ex : ∀ L s π, Γ.extract L s π = (((hashed Tr e (digests R X) sa co).candidates (hashedFaker id n sh op pa) L (U.st s) π).filterMap
      fun y => U.read s π.later.m0 y.1 π.later.m1 π.later.msgs y.2).find? (U.rel s))
    (pl : Plain Tr) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean) (rd : U.Reads D)
    (hM : 0 < M) (nm : X.binds ∨ sa.Room M) (hD : M ≤ card X.D) (hC : M ≤ card S.Com) :
    Γ.Extracts Pt.law fun q n m => let N : ℝ := q + n * ns + m * nv
      (q + n * ns' + m * nv') * roundErr S X.sizes (card S.Chal) ε + 7 * N ^ 2 / M :=
  extracts_at (μ := .plain) trivial sp law hs hv ex pl inj gr bo rd hM nm hD hC
end Vrf.Vole.Sound
