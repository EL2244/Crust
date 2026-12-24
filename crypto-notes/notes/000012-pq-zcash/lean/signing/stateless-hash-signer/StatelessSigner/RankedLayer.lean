import StatelessSigner.CorruptionLayerHop
/-! The derivation layer with accounts ranked over all devices. -/
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive.DerivedLayers
open QuantumForgery RandomFunctionGame
section lists
variable {D Lab X Y α : Type}
noncomputable def st (θ : Hs (Qy D (Lab × X) Y) α) (l : List (D × Lab)) : Qy D (Lab × X) Y → List (D × Lab)
  | .use d x => if asked θ (.corrupt d) then l else ins l (d, x.1)
  | _ => l
noncomputable def gl : Hs (Qy D (Lab × X) Y) α → List (D × Lab)
  | [] => []
  | e :: θ => st θ (gl θ) e.1
/-- At most r accounts in all. -/
def Few (r : ℕ) (θ : Hs (Qy D (Lab × X) Y) α) : Prop :=
  Set.ncard {a : D × Lab | ∃ x, asked θ (.use a.1 (a.2, x))} ≤ r
theorem st_cases (θ : Hs (Qy D (Lab × X) Y) α) (l q) :
    st θ l q = l ∨ ∃ d x, q = .use d x ∧ ¬ asked θ (.corrupt d) ∧ st θ l q = ins l (d, x.1) := by
  cases q with
  | use d x =>
    by_cases k : asked θ (.corrupt d)
    · exact .inl (if_pos k)
    · exact .inr ⟨d, x, rfl, k, if_neg k⟩
  | _ => left; rfl
theorem gl_nodup (θ : Hs (Qy D (Lab × X) Y) α) : (gl θ).Nodup := by
  induction θ with
  | nil => simp [gl]
  | cons e θ ih =>
    rw [gl]
    rcases st_cases θ (gl θ) e.1 with h | ⟨_, x, -, -, h⟩ <;> rw [h]
    · exact ih
    · exact ins_nodup _ ih
theorem gl_prefix_mono {η θ : Hs (Qy D (Lab × X) Y) α} (h : η <:+ θ) :
    gl η <+: gl θ ∧ ∀ a ∈ gl θ, asked η (.corrupt a.1) → a ∈ gl η := by
  obtain ⟨s, rfl⟩ := h
  induction s with
  | nil => exact ⟨List.prefix_rfl, fun _ h _ => h⟩
  | cons e s ih =>
    rw [List.cons_append, gl]
    rcases st_cases (s ++ η) (gl (s ++ η)) e.1 with h | ⟨d, x, -, c, h⟩ <;> rw [h]
    · exact ih
    · refine ⟨ih.1.trans (ins_pre _ _), fun a m k => ?_⟩
      rcases (mem_ins _ _ _).1 m with m | rfl
      · exact ih.2 a m k
      · exact absurd (asked_up (List.suffix_append _ _) k) c
theorem Gm (θ : Hs (Qy D (Lab × X) Y) α) (d y) : (d, y) ∈ gl θ ↔ y ∈ lab θ d := by
  induction θ with
  | nil => simp [gl, lab]
  | cons e θ ih =>
    rcases e with ⟨⟨d', x⟩ | _ | _, a⟩ <;> try exact ih
    by_cases z : d' = d
    · subst z; by_cases k : asked θ (.corrupt d') <;> simp [gl, lab, st, SeedDerive.stp, k, mem_ins, ih]
    · by_cases k : asked θ (.corrupt d') <;> simp [gl, lab, st, SeedDerive.stp, k, mem_ins, ih, z, Ne.symm z]
theorem gl_length_le [Finite D] [Finite Lab] {r} {θ : Hs (Qy D (Lab × X) Y) α} (h : Few r θ) : (gl θ).length ≤ r := by
  refine le_trans ?_ h
  rw [← List.toFinset_card_of_nodup (gl_nodup θ), ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun y hy => lab_mem_asked θ y.1 y.2 ((Gm _ _ _).1 (by simpa using hy))) (Set.toFinite _)
theorem gidx {η θ : Hs (Qy D (Lab × X) Y) α} (s : η <:+ θ) {y} (h : y ∈ gl η ∨ asked η (.corrupt y.1)) (i : ℕ) :
    (gl θ)[i]? = some y ↔ (gl η)[i]? = some y := by
  refine ⟨fun a => ?_, pre_get (gl_prefix_mono s).1⟩
  obtain ⟨j, b⟩ := List.getElem?_of_mem (h.elim id ((gl_prefix_mono s).2 y (List.mem_of_getElem? a)))
  rwa [get_inj (gl_nodup θ) a (pre_get (gl_prefix_mono s).1 b)]
theorem st_ins {θ : Hs (Qy D (Lab × X) Y) α} {d} {x : Lab × X}
    (k : asked θ (.corrupt d) → (d, x.1) ∈ gl θ) : st θ (gl θ) (.use d x) = ins (gl θ) (d, x.1) := by
  by_cases z : asked θ (.corrupt d)
  · simp [st, z, ins, k z]
  · simp [st, z]
end lists
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd

def EvT (r : ℕ) (f : G.F) (T : D → Sl) (o : D × Lab × G.O) (θ : Hs Q' A') : Prop :=
  (G.win f ((T o.1).1 o.2.1) o.2.2 {x | asked θ (.use o.1 (o.2.1, x))} ∧ ∃ x, asked θ (.use o.1 (o.2.1, x))) ∧
  ¬ asked θ (.corrupt o.1) ∧ (∀ d l, G.lim {x | asked θ (.use d (l, x))}) ∧ OpenedBefore θ ∧ Few r θ
noncomputable def TT (T : D → Sl) (sd : Fin r → G.Sd) (l : List (D × Lab)) (d : D) : Sl :=
  (ovr (fun (i : Fin r) y => l[i.1]? = some (d, y)) sd (T d).1, (T d).2)
noncomputable def ansT (f : G.F) (m : D → S0) (h : S0 → Sl) (T : D → Sl) (sd : Fin r → G.Sd)
    (θ : Hs Q' A') (q : Q') : A' :=
  gen G f m (fun d => asked θ (.corrupt d)) h (TT G T sd (st θ (gl θ) q)) q
theorem TT_at (T : D → Sl) (sd : Fin r → G.Sd) {l : List (D × Lab)} {d} (nd : l.Nodup) {i : Fin r} {y}
    (h : l[i.1]? = some (d, y)) : (TT G T sd l d).1 y = sd i :=
  ovr_at (Rel := fun (i : Fin r) y => l[i.1]? = some (d, y)) h fun _ k => Fin.ext (get_inj nd k h)
variable (R' : Reg (Qy D (Lab × G.X) (G.Y ⊕ S0)) (((G.A × Sib) ⊕ G.A ⊕ (Lab → G.Sd) × Sib) ⊕ S0))
  (m : D → S0) (h : S0 → (Lab → G.Sd) × Sib) (T : D → (Lab → G.Sd) × Sib) [Nonempty (Fin r)]
variable (r) in
noncomputable def RT : Reg Qb Ab where
  X := R'.X
  Z := R'.Z
  pt x := match R'.pt x with
    | .ev (.inl y) => .ev y
    | _ => .ev (Classical.arbitrary _)
  act x a := match R'.pt x with
    | .ev (.inl _) => R'.act x (wrap G h a)
    | _ => 1
noncomputable def askT {R : Reg Qb Ab} {O : Type} :
    List (Fin r) → (Fin r → G.Sd) → ((Fin r → G.Sd) → Prog R O) → Prog R O
  | [], kn, k => k kn
  | i :: l, kn, k => .ask (.corrupt i) fun a => askT l (update kn i (a.getRight?.getD (kn i))) k
noncomputable def own (l : List (D × Lab)) (d : D) : List (Fin r) :=
  (List.finRange r).filter fun i => decide (∃ y, l[i.1]? = some (d, y))
theorem askT_n {R : Reg Qb Ab} {O : Type} (l kn) (k : _ → Prog R O) (q c) :
    ((∀ kn, nq (k kn) q) → nq (askT G l kn k) q) ∧
    ((∀ kn, nc Qy.isEv (k kn) c) → nc Qy.isEv (askT G l kn k) c) := by
  induction l generalizing kn with
  | nil => exact ⟨fun a => a _, fun a => a _⟩
  | cons i l ih => exact ⟨fun a _ => (ih _).1 a, fun a => ⟨c, by simp [Qy.isEv], fun _ => (ih _).2 a⟩⟩
variable {R'}
noncomputable def simT : Prog R' (D × Lab × G.O) → Hs Q' A' → (Fin r → G.Sd) →
    Prog (RT G r R' h) ((Fin r) × G.O)
  | .done o, η, _ => .done (Classical.epsilon fun u => (gl η)[u.1]? = some (o.1, o.2.1), o.2.2)
  | .meas n K hK nx, η, kn => .meas n K hK fun i => simT (nx i) η kn
  | .qry p, η, kn => .qry (.meas 1 (fun _ => orcL (SeedDerive.R2 G R') (ansT G (Classical.arbitrary _) m h T kn η))
      (fun ψ => by rw [Fin.sum_univ_one]; exact (norm_orc (R := R2 G R') _ ψ).le) fun _ => simT p η kn)
  | .ask (.use d x) nx, η, kn =>
      if k : (asked η (.corrupt d) → (d, x.1) ∈ gl η) ∧ ∃ i : Fin r, (ins (gl η) (d, x.1))[i.1]? = some (d, x.1) then
        .ask (.use k.2.choose x.2) fun a => simT (nx (wrapU G T d a)) ((.use d x, wrapU G T d a) :: η) kn
      else .done (Classical.arbitrary _)
  | .ask (.corrupt d) nx, η, kn =>
      askT G (own (gl η) d) kn fun kn' => simT (nx (.inr (m d))) ((.corrupt d, .inr (m d)) :: η) kn'
  | .ask (.ev (.inl y)) nx, η, kn =>
      .ask (.ev y) fun a => simT (nx (wrap G h a)) ((.ev (.inl y), wrap G h a) :: η) kn
  | .ask (.ev (.inr s)) nx, η, kn =>
      simT (nx (ansT G (Classical.arbitrary _) m h T kn η (.ev (.inr s))))
        ((.ev (.inr s), ansT G (Classical.arbitrary _) m h T kn η (.ev (.inr s))) :: η) kn
theorem nq_simT (p : Prog R' (D × Lab × G.O)) (η) (kn : Fin r → G.Sd) (q) (hq : nq p q) :
    nq (simT G m h T p η kn) q := by
  induction p generalizing η kn q with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (hq i)
  | qry p ih => obtain ⟨q', e, k⟩ := hq; exact ⟨q', e, fun _ => ih _ _ _ k⟩
  | ask y nx ih =>
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [simT]
    · split_ifs
      · exact fun a => ih _ _ _ _ (hq _)
      · trivial
    · exact (askT_n G _ _ _ q 0).1 fun _ => ih _ _ _ _ (hq _)
    · exact fun a => ih _ _ _ _ (hq _)
    · exact ih _ _ _ _ (hq _)
theorem nc_simT (p : Prog R' (D × Lab × G.O)) (η) (kn : Fin r → G.Sd) (c) (hc : nc Qy.isEv p c) :
    nc Qy.isEv (simT G m h T p η kn) c := by
  induction p generalizing η kn c with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (hc i)
  | qry p ih => exact fun _ => ih _ _ _ hc
  | ask y nx ih =>
    obtain ⟨c', e, k⟩ := hc
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [simT] <;>
      (first | rw [if_pos (by exact True.intro)] at e | rw [if_neg (by exact id), add_zero] at e) <;> subst e
    · split_ifs
      · exact ⟨_, by simp [Qy.isEv], fun a => ih _ _ _ _ (k _)⟩
      · trivial
    · exact (askT_n G _ _ _ 0 _).2 fun _ => ih _ _ _ _ (k _)
    · exact ⟨c', by simp [Qy.isEv], fun a => ih _ _ _ _ (k _)⟩
    · exact nc_succ _ _ (ih _ _ _ _ (k _))

variable (f : G.F) (sd : Fin r → G.Sd)
theorem askT_p {R : Reg Qb Ab} {O : Type} (l kn) (k : _ → Prog R O) (E θ ψ) :
    ∃ kn' θ', prob (fun _ => G.ans f sd) E (askT G l kn k) θ ψ = prob (fun _ => G.ans f sd) E (k kn') θ' ψ ∧
      (∀ u, kn u = sd u ∨ u ∈ l → kn' u = sd u) ∧ (∀ u x, asked θ' (.use u x) ↔ asked θ (.use u x)) ∧
      ∀ u, asked θ' (.corrupt u) → u ∈ l ∨ asked θ (.corrupt u) := by
  induction l generalizing kn θ with
  | nil => exact ⟨kn, θ, rfl, by simp, fun _ _ => Iff.rfl, fun _ => .inr⟩
  | cons i l ih =>
    obtain ⟨kn', θ', a, b, e, g⟩ := ih (update kn i (sd i)) ((.corrupt i, .inr (sd i)) :: θ)
    refine ⟨kn', θ', ?_, fun u hu => b u ?_, fun u x => ?_, fun u hu => ?_⟩
    · rw [← a]; simp [prob, askT, tot, Game.ans]
    · by_cases z : u = i
      · left; simp [z]
      · rw [update_of_ne z]; exact hu.imp id fun w => (List.mem_cons.1 w).resolve_left z
    · rw [e, asked_cons]; simp
    · rcases g u hu with w | w
      · exact .inl (List.mem_cons_of_mem _ w)
      · rcases (asked_cons _ _ _).1 w with w | w
        · injection w with w; exact .inl (w ▸ List.mem_cons_self)
        · exact .inr w
structure InvT (η : Hs Q' A') (θ : Hs Qb Ab) (kn : Fin r → G.Sd) : Prop where
  i1 : ∀ (u : Fin r) a, (gl η)[u.1]? = some a → asked η (.corrupt a.1) → kn u = sd u
  i2 : ∀ u, asked θ (.corrupt u) → ∃ a, (gl η)[u.1]? = some a ∧ asked η (.corrupt a.1)
  i3 : ∀ u x, asked θ (.use u x) ↔ ∃ a, (gl η)[u.1]? = some a ∧ asked η (.use a.1 (a.2, x))
  i4 : OpenedBefore η
theorem ansT_kn {η : Hs Q' A'} {kn : Fin r → G.Sd}
    (i : ∀ (u : Fin r) a, (gl η)[u.1]? = some a → asked η (.corrupt a.1) → kn u = sd u) (f' s) :
    ansT G f' m h T kn η (.ev (.inr s)) = ansT G f m h T sd η (.ev (.inr s)) := by
  simp only [ansT, gen]; congr 3
  refine ovr_congr (fun _ => Iff.rfl) (fun d k => ?_) rfl
  refine Prod.ext (funext fun y => ?_) rfl
  simp only [TT]
  refine ovr_congr (fun _ => Iff.rfl) (fun j w => ?_) rfl
  exact i j (d, y) w k.1
theorem InvT.skip {η θ kn} (I : InvT G (D := D) (S0 := S0) (Lab := Lab) (Sib := Sib) sd η θ kn) (y a) :
    InvT G sd ((.ev y, a) :: η) θ kn :=
  ⟨by simpa only [asked_cons, gl, st, reduceCtorEq, false_or] using I.i1,
    by simpa only [asked_cons, gl, st, reduceCtorEq, false_or] using I.i2,
    by simpa only [asked_cons, gl, st, reduceCtorEq, false_or] using I.i3, opened_cons.2 ⟨by simp, I.i4⟩⟩
theorem prob_simT [Finite D] (hR : ∀ x, (R'.pt x).isEv) (p : Prog R' (D × Lab × G.O)) (η θ kn) (ψ : R'.St)
    (I : InvT G sd η θ kn) :
    prob (ansT G f m h T sd) (fun o η => EvT G r f (TT G T sd (gl η)) o η) p η ψ ≤
      prob (R := RT G r R' h) (fun _ => G.ans f sd) (fun o θ => Wins G f sd o θ ∧ True) (simT G m h T p η kn) θ ψ := by
  induction p generalizing η θ kn ψ with
  | done o =>
    refine mul_le_mul_of_nonneg_right (ind_mono ?_) (by positivity)
    rintro ⟨⟨w, x, a⟩, nc, lim, od, few⟩
    obtain ⟨i, b⟩ := List.getElem?_of_mem ((Gm _ _ _).2 (use_mem_lab (.inl nc) a))
    have hi : i < r := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 (gl_length_le few)
    have sp := Classical.epsilon_spec (p := fun u : Fin r => (gl η)[u.1]? = some (o.1, o.2.1)) ⟨⟨i, hi⟩, b⟩
    generalize Classical.epsilon (α := Fin r) _ = u at sp
    have s' : ∀ (u : Fin r) l, (gl η)[u.1]? = some l →
        {x | asked θ (.use u x)} = {x | asked η (.use l.1 (l.2, x))} := fun u l k => by
      ext x; simp only [Set.mem_setOf_eq, I.i3, k, Option.some.injEq, exists_eq_left']
    refine ⟨⟨?_, fun k => ?_, fun u => ?_⟩, trivial⟩
    · rw [TT_at G T sd (gl_nodup η) sp] at w
      rwa [s' _ _ sp]
    · obtain ⟨a, k1, k2⟩ := I.i2 _ k
      cases sp.symm.trans k1; exact nc k2
    · cases k : (gl η)[u.1]? with
      | none =>
        have : {x | asked θ (.use u x)} = ∅ := by ext x; simp [I.i3, k]
        rw [this]; exact G.lim0
      | some l => rw [s' u l k]; exact lim _ _
  | meas n K hK nx ih => exact sum_le_sum (s := univ) fun i _ => ih i _ _ _ (K i ψ) I
  | qry p ih =>
    have := ih η θ kn (orc (ansT G f m h T sd η) ψ) I
    have e : orc (ansT G f m h T sd η) ψ = orcL (SeedDerive.R2 G R') (ansT G (Classical.arbitrary _) m h T kn η)
        (orc (R := RT G r R' h) (G.ans f sd) ψ) := by
      ext ⟨x, z⟩
      have := hR x
      show ψ (x, R'.act x (ansT G f m h T sd η (R'.pt x)) z) = ψ (x, (RT G r R' h).act x
        (G.ans f sd ((RT G r R' h).pt x)) ((SeedDerive.R2 G R').act x (ansT G (Classical.arbitrary _) m h T kn η (R'.pt x)) z))
      simp only [RT, R2]
      rcases k : R'.pt x with _ | _ | y | s
      · simp [k, Qy.isEv] at this
      · simp [k, Qy.isEv] at this
      · rfl
      · rw [ansT_kn G m h T f sd I.i1]; rfl
    simp only [prob, simT, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Fin.sum_univ_one] at this ⊢
    exact this.trans (le_of_eq (congrArg _ e))
  | ask y nx ih =>
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [simT]
    · split_ifs with k
      · have lb : ∀ a : A', gl ((.use d x, a) :: η) = ins (gl η) (d, x.1) := fun a => st_ins k.1
        have sp := k.2.choose_spec
        generalize k.2.choose = j at sp
        have e : ansT G f m h T sd η (.use d x) = wrapU G T d (G.ans f sd (.use j x.2)) := by
          simp only [ansT, SeedDerive.gen, wrapU, Game.ans]
          rw [TT_at G T sd (i := j) (by rw [st_ins k.1]; exact ins_nodup _ (gl_nodup η)) (by rw [st_ins k.1]; exact sp)]
          rfl
        have := ih (wrapU G T d (G.ans f sd (.use j x.2))) ((.use d x, wrapU G T d (G.ans f sd (.use j x.2))) :: η)
          ((.use j x.2, G.ans f sd (.use j x.2)) :: θ) kn ψ
          ⟨fun u a b c => ?_, fun u b => ?_, fun u y => ?_,
            opened_cons.2 ⟨fun u y e c => by cases e; exact lab_mem_asked _ _ _ ((Gm _ _ _).1 (k.1 c)), I.i4⟩⟩
        · simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add, e] at this ⊢
          exact this
        · have c := ((asked_cons _ _ _).1 c).resolve_left (by simp)
          exact I.i1 u a ((gidx (List.suffix_cons _ _) (.inr c) _).1 b) c
        · obtain ⟨a, b, c⟩ := I.i2 u (((asked_cons _ _ _).1 b).resolve_left (by simp))
          exact ⟨a, pre_get (gl_prefix_mono (List.suffix_cons _ _)).1 b, (asked_cons _ _ _).2 (.inr c)⟩
        · simp only [asked_cons, I.i3]
          constructor
          · rintro (a | ⟨l, a, b⟩)
            · injection a with a b; subst a b; exact ⟨(d, x.1), (lb _).symm ▸ sp, .inl rfl⟩
            · exact ⟨l, pre_get (gl_prefix_mono (List.suffix_cons _ _)).1 a, .inr b⟩
          · rintro ⟨l, a, b | b⟩
            · injection b with b c; subst b c
              rw [lb] at a
              left; rw [show j = u from Fin.ext (get_inj (ins_nodup _ (gl_nodup η)) sp a)]
            · exact .inr ⟨l, (gidx (List.suffix_cons _ _) (.inl ((Gm _ _ _).2 (used_label_mem I.i4 b))) _).1 a, b⟩
      · refine le_trans (le_of_eq ?_) (prob_nonneg _ _ _ _)
        simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add]
        refine tot_zero (fun η => OpenedBefore η ∧ (gl η).length ≤ r) (fun e η w => ⟨(opened_cons.1 w.1).2,
          (gl_prefix_mono (List.suffix_cons _ _)).1.length_le.trans w.2⟩)
          (fun o η w => ind_neg fun v => w ⟨v.2.2.2.1, gl_length_le v.2.2.2.2⟩) (by simp) (by simp)
          _ _ _ fun w => k ?_
        have c : asked η (.corrupt d) → (d, x.1) ∈ gl η := fun z =>
          ((opened_cons.1 w.1).1 d x rfl z).elim fun y v => (Gm _ _ _).2 (used_label_mem I.i4 (x := (x.1, y)) v)
        have w2 := w.2
        rw [gl, st_ins c] at w2
        obtain ⟨i, b⟩ := List.getElem?_of_mem ((mem_ins (gl η) (d, x.1) _).2 (.inr rfl))
        exact ⟨c, ⟨i, lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 w2⟩, b⟩
    · obtain ⟨kn', θ', a, b, e, g⟩ := askT_p G f sd (R := RT G r R' h) (own (gl η) d) kn
        (fun kn' => simT G m h T (nx (.inr (m d))) ((.corrupt d, .inr (m d)) :: η) kn') (fun o θ => Wins G f sd o θ ∧ True) θ ψ
      rw [a]
      have ow : ∀ u : Fin r, u ∈ own (gl η) d ↔ ∃ y, (gl η)[u.1]? = some (d, y) := by simp [own]
      have := ih (.inr (m d)) ((.corrupt d, .inr (m d)) :: η) θ' kn' ψ
        ⟨fun u z w k => b u ?_, fun u k => ?_,
          fun u x => by simpa only [e, asked_cons, gl, st, reduceCtorEq, false_or] using I.i3 u x,
          opened_cons.2 ⟨by simp, I.i4⟩⟩
      · simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
        exact this
      · rcases (asked_cons _ _ _).1 k with k | k
        · injection k with k; subst k; exact .inr ((ow u).2 ⟨z.2, w⟩)
        · exact .inl (I.i1 u z w k)
      · rcases g u k with k | k
        · obtain ⟨y, w⟩ := (ow u).1 k; exact ⟨_, w, (asked_cons _ _ _).2 (.inl rfl)⟩
        · obtain ⟨y, w, v⟩ := I.i2 u k; exact ⟨y, w, (asked_cons _ _ _).2 (.inr v)⟩
    · have J := I.skip G sd (.inl y) (wrap G h (G.ans f sd (.ev y)))
      have := ih (wrap G h (G.ans f sd (.ev y))) _ ((.ev y, G.ans f sd (.ev y)) :: θ) kn ψ
        ⟨J.i1, fun u k => J.i2 u (((asked_cons _ _ _).1 k).resolve_left (by simp)),
          fun u x => ((asked_cons _ _ _).trans (or_iff_right (by simp))).trans (J.i3 u x), J.i4⟩
      simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
      exact this
    · rw [ansT_kn G m h T f sd I.i1]
      simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using ih _ _ θ kn ψ (I.skip G sd _ _)
end HashSigs.SeedDerive.DerivedLayers
