import StatelessSigner.CorruptedDerivedSeeds
/-! The derivation layer: accounts opened before a corruption may be used after it. -/
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive.DerivedLayers
open QuantumForgery RandomFunctionGame
/-- No new account is opened on a corrupted device. -/
def OpenedBefore {D Lab X Y α : Type} (θ : Hs (Qy D (Lab × X) Y) α) : Prop :=
  ∀ η d x a, (.use d x, a) :: η <:+ θ → asked η (.corrupt d) → ∃ y, asked η (.use d (x.1, y))
theorem opened_cons {D Lab X Y α : Type} {θ : Hs (Qy D (Lab × X) Y) α} {q a} :
    OpenedBefore ((q, a) :: θ) ↔ (∀ u x, q = .use u x → asked θ (.corrupt u) → ∃ y, asked θ (.use u (x.1, y))) ∧ OpenedBefore θ := by
  refine ⟨fun h => ⟨fun u x e => h θ u x a (e ▸ List.suffix_rfl),
    fun η u x b s => h η u x b (s.trans (List.suffix_cons _ _))⟩, fun h η u x b s => ?_⟩
  rcases List.suffix_cons_iff.1 s with k | k
  · injection k with k1 k2; injection k1 with k1; exact k2 ▸ h.1 u x k1.symm
  · exact h.2 _ _ _ _ k
theorem used_label_mem {D Lab X Y α : Type} {θ : Hs (Qy D (Lab × X) Y) α} (c : OpenedBefore θ) {d x} (h : asked θ (.use d x)) :
    x.1 ∈ lab θ d := by
  induction θ generalizing x with
  | nil => simp [asked] at h
  | cons e θ ih =>
    obtain ⟨q, a⟩ := e
    have up := (lab_prefix (List.suffix_cons (q, a) θ) d).1.subset
    rcases (asked_cons _ _ _).1 h with k | k
    · by_cases z : asked θ (.corrupt d)
      · obtain ⟨y, w⟩ := (opened_cons.1 c).1 d x k z
        exact up (ih (opened_cons.1 c).2 w :)
      · cases k; simp [lab, SeedDerive.stp, z, mem_ins]
    · exact up (ih (opened_cons.1 c).2 k)
theorem stp_ins {D Lab X Y α : Type} {θ : Hs (Qy D (Lab × X) Y) α} {d} {x : Lab × X}
    (k : asked θ (.corrupt d) → x.1 ∈ lab θ d) : SeedDerive.stp θ d (lab θ d) (.use d x) = ins (lab θ d) x.1 := by
  by_cases z : asked θ (.corrupt d)
  · simp [SeedDerive.stp, z, ins, k z]
  · simp [SeedDerive.stp, z]
def Wins (G : Game) {U α : Type} (f : G.F) (s : U → G.Sd) (o : U × G.O) (θ : Hs (Qy U G.X G.Y) α) : Prop :=
  G.win f (s o.1) o.2 {x | asked θ (.use o.1 x)} ∧ ¬ asked θ (.corrupt o.1) ∧ ∀ u, G.lim {x | asked θ (.use u x)}
/-- As Game.Sec, for runs whose history meets od. -/
def Sec (G : Game) {U : Type} [Fintype U] {C : Type} [Fintype C] (law : U → C → G.Sd)
    (od : Hs (Qy U G.X G.Y) (G.A ⊕ G.Sd) → Prop) (a b φ : ℝ) : Prop :=
  ∀ (R : Reg (Qy U G.X G.Y) (G.A ⊕ G.Sd)) (p : Prog R (U × G.O)) (ψ : R.St) (q c : ℕ),
    (∀ x, (R.pt x).isEv) → ‖ψ‖ = 1 → nq p q → nc Qy.isEv p c →
    √(𝔼 ω : G.F × (U → C), prob (fun _ => G.ans ω.1 fun u => law u (ω.2 u))
      (fun o θ => Wins G ω.1 (fun u => law u (ω.2 u)) o θ ∧ od θ) p [] ψ) ≤ 2 * q * a + √(c * b + φ)
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (D × Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd

def Evt (r : ℕ) (f : G.F) (T : D → Sl) (o : D × Lab × G.O) (θ : Hs Q' A') : Prop :=
  (G.win f ((T o.1).1 o.2.1) o.2.2 {x | asked θ (.use o.1 (o.2.1, x))} ∧ ∃ x, asked θ (.use o.1 (o.2.1, x))) ∧
  ¬ asked θ (.corrupt o.1) ∧
  (∀ d, Set.ncard {l | ∃ x, asked θ (.use d (l, x))} ≤ r ∧ ∀ l, G.lim {x | asked θ (.use d (l, x))}) ∧ OpenedBefore θ
variable (R' : Reg (Qy D (Lab × G.X) (G.Y ⊕ S0)) (((G.A × Sib) ⊕ G.A ⊕ (Lab → G.Sd) × Sib) ⊕ S0))
  (m : D → S0) (h : S0 → (Lab → G.Sd) × Sib) (T : D → (Lab → G.Sd) × Sib) [Nonempty (D × Fin r)]
variable {R'}
noncomputable def sim : Prog R' (D × Lab × G.O) → Hs Q' A' → (D × Fin r → G.Sd) →
    Prog (RB G r R' h) ((D × Fin r) × G.O)
  | .done o, η, _ => .done (Classical.epsilon fun u => u.1 = o.1 ∧ (lab η o.1)[u.2.1]? = some o.2.1, o.2.2)
  | .meas n K hK nx, η, kn => .meas n K hK fun i => sim (nx i) η kn
  | .qry p, η, kn => .qry (.meas 1 (fun _ => orcL (SeedDerive.R2 G R') (SeedDerive.ansL G (Classical.arbitrary _) m h T kn η))
      (fun ψ => by rw [Fin.sum_univ_one]; exact (norm_orc (R := R2 G R') _ ψ).le) fun _ => sim p η kn)
  | .ask (.use d x) nx, η, kn =>
      if k : (asked η (.corrupt d) → x.1 ∈ lab η d) ∧ ∃ i : Fin r, (ins (lab η d) x.1)[i.1]? = some x.1 then
        .ask (.use (d, k.2.choose) x.2) fun a => sim (nx (wrapU G T d a)) ((.use d x, wrapU G T d a) :: η) kn
      else .done (Classical.arbitrary _)
  | .ask (.corrupt d) nx, η, kn =>
      askAll G d (List.finRange r) kn fun kn' => sim (nx (.inr (m d))) ((.corrupt d, .inr (m d)) :: η) kn'
  | .ask (.ev (.inl y)) nx, η, kn =>
      .ask (.ev y) fun a => sim (nx (wrap G h a)) ((.ev (.inl y), wrap G h a) :: η) kn
  | .ask (.ev (.inr s)) nx, η, kn =>
      sim (nx (SeedDerive.ansL G (Classical.arbitrary _) m h T kn η (.ev (.inr s))))
        ((.ev (.inr s), SeedDerive.ansL G (Classical.arbitrary _) m h T kn η (.ev (.inr s))) :: η) kn
theorem nq_sim (p : Prog R' (D × Lab × G.O)) (η) (kn : D × Fin r → G.Sd) (q) (hq : nq p q) :
    nq (sim G m h T p η kn) q := by
  induction p generalizing η kn q with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (hq i)
  | qry p ih => obtain ⟨q', e, k⟩ := hq; exact ⟨q', e, fun _ => ih _ _ _ k⟩
  | ask y nx ih =>
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [sim]
    · split_ifs
      · exact fun a => ih _ _ _ _ (hq _)
      · trivial
    · exact (askAll_n G d _ _ _ q 0).1 fun _ => ih _ _ _ _ (hq _)
    · exact fun a => ih _ _ _ _ (hq _)
    · exact ih _ _ _ _ (hq _)
theorem nc_sim (p : Prog R' (D × Lab × G.O)) (η) (kn : D × Fin r → G.Sd) (c) (hc : nc Qy.isEv p c) :
    nc Qy.isEv (sim G m h T p η kn) c := by
  induction p generalizing η kn c with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (hc i)
  | qry p ih => exact fun _ => ih _ _ _ hc
  | ask y nx ih =>
    obtain ⟨c', e, k⟩ := hc
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [sim] <;>
      (first | rw [if_pos (by exact True.intro)] at e | rw [if_neg (by exact id), add_zero] at e) <;> subst e
    · split_ifs
      · exact ⟨_, by simp [Qy.isEv], fun a => ih _ _ _ _ (k _)⟩
      · trivial
    · exact (askAll_n G d _ _ _ 0 _).2 fun _ => ih _ _ _ _ (k _)
    · exact ⟨c', by simp [Qy.isEv], fun a => ih _ _ _ _ (k _)⟩
    · exact nc_succ _ _ (ih _ _ _ _ (k _))

variable (f : G.F) (sd : D × Fin r → G.Sd)
structure Inv (η : Hs Q' A') (θ : Hs Qb Ab) (kn : D × Fin r → G.Sd) : Prop where
  i1 : ∀ u, asked η (.corrupt u.1) → kn u = sd u
  i2 : ∀ u, asked θ (.corrupt u) → asked η (.corrupt u.1)
  i3 : ∀ u x, asked θ (.use u x) ↔ ∃ l, (lab η u.1)[u.2.1]? = some l ∧ asked η (.use u.1 (l, x))
  i4 : OpenedBefore η
theorem Inv.skip {η θ kn} (I : Inv G (S0 := S0) (Lab := Lab) (Sib := Sib) sd η θ kn) (y a) : Inv G sd ((.ev y, a) :: η) θ kn :=
  ⟨by simpa [asked_cons] using I.i1, by simpa [asked_cons] using I.i2, by simpa [asked_cons, lab, SeedDerive.stp] using I.i3,
    opened_cons.2 ⟨by simp, I.i4⟩⟩
theorem prob_sim (hR : ∀ x, (R'.pt x).isEv) (p : Prog R' (D × Lab × G.O)) (η θ kn) (ψ : R'.St)
    (I : Inv G sd η θ kn) :
    prob (SeedDerive.ansL G f m h T sd) (fun o η => Evt G r f (TL G T sd (lab η)) o η) p η ψ ≤
      prob (R := RB G r R' h) (fun _ => G.ans f sd) (fun o θ => Wins G f sd o θ ∧ True) (sim G m h T p η kn) θ ψ := by
  induction p generalizing η θ kn ψ with
  | done o =>
    refine mul_le_mul_of_nonneg_right (ind_mono ?_) (by positivity)
    rintro ⟨⟨w, x, a⟩, nc, lim, od⟩
    obtain ⟨i, b⟩ := List.getElem?_of_mem (use_mem_lab (.inl nc) a)
    have hi : i < r := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 ((lab_length_le η _).trans (lim _).1)
    have sp := Classical.epsilon_spec (p := fun u : D × Fin r => u.1 = o.1 ∧ (lab η o.1)[u.2.1]? = some o.2.1)
      ⟨(o.1, ⟨i, hi⟩), rfl, b⟩
    generalize Classical.epsilon (α := D × Fin r) _ = u at sp
    have st : ∀ (u : D × Fin r) l, (lab η u.1)[u.2.1]? = some l →
        {x | asked θ (.use u x)} = {x | asked η (.use u.1 (l, x))} := fun u l k => by
      ext x; simp [I.i3, k]
    obtain ⟨d, j⟩ := u
    obtain ⟨rfl, sp⟩ := sp
    refine ⟨⟨?_, fun k => nc (I.i2 _ k), fun u => ?_⟩, trivial⟩
    · rw [TL_at G T sd (lab_nodup η _) sp] at w
      rwa [st _ _ sp]
    · cases k : (lab η u.1)[u.2.1]? with
      | none =>
        have : {x | asked θ (.use u x)} = ∅ := by ext x; simp [I.i3, k]
        rw [this]; exact G.lim0
      | some l => rw [st u l k]; exact (lim _).2 l
  | meas n K hK nx ih => exact sum_le_sum (s := univ) fun i _ => ih i _ _ _ (K i ψ) I
  | qry p ih =>
    have := ih η θ kn (orc (SeedDerive.ansL G f m h T sd η) ψ) I
    have e : orc (SeedDerive.ansL G f m h T sd η) ψ = orcL (SeedDerive.R2 G R') (SeedDerive.ansL G (Classical.arbitrary _) m h T kn η)
        (orc (R := RB G r R' h) (G.ans f sd) ψ) := by
      ext ⟨x, z⟩
      have := hR x
      show ψ (x, R'.act x (SeedDerive.ansL G f m h T sd η (R'.pt x)) z) = ψ (x, (RB G r R' h).act x
        (G.ans f sd ((RB G r R' h).pt x)) ((SeedDerive.R2 G R').act x (SeedDerive.ansL G (Classical.arbitrary _) m h T kn η (R'.pt x)) z))
      simp only [RB, R2]
      rcases k : R'.pt x with _ | _ | y | s
      · simp [k, Qy.isEv] at this
      · simp [k, Qy.isEv] at this
      · rfl
      · rw [ansL_kn G m h T f sd I.i1]; rfl
    simp only [prob, sim, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Fin.sum_univ_one] at this ⊢
    exact this.trans (le_of_eq (congrArg _ e))
  | ask y nx ih =>
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [sim]
    · split_ifs with k
      · have lb : ∀ a : A', lab ((.use d x, a) :: η) d = ins (lab η d) x.1 := fun a => stp_ins k.1
        have sp := k.2.choose_spec
        generalize k.2.choose = j at sp
        have e : SeedDerive.ansL G f m h T sd η (.use d x) = wrapU G T d (G.ans f sd (.use (d, j) x.2)) := by
          simp only [SeedDerive.ansL, SeedDerive.gen, wrapU, Game.ans]
          rw [TL_at G T sd (i := j) (by rw [stp_ins k.1]; exact ins_nodup _ (lab_nodup η d)) (by rw [stp_ins k.1]; exact sp)]
          rfl
        have := ih (wrapU G T d (G.ans f sd (.use (d, j) x.2))) ((.use d x, wrapU G T d (G.ans f sd (.use (d, j) x.2))) :: η)
          ((.use (d, j) x.2, G.ans f sd (.use (d, j) x.2)) :: θ) kn ψ
          ⟨by simpa [asked_cons] using I.i1, by simpa [asked_cons] using I.i2, fun u y => ?_,
            opened_cons.2 ⟨fun u y e c => by cases e; exact lab_mem_asked _ _ _ (k.1 c), I.i4⟩⟩
        · simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add, e] at this ⊢
          exact this
        · simp only [asked_cons, I.i3]
          constructor
          · rintro (a | ⟨l, a, b⟩)
            · injection a with a b; subst a b; exact ⟨x.1, (lb _).symm ▸ sp, .inl rfl⟩
            · exact ⟨l, pre_get (lab_prefix (List.suffix_cons _ _) _).1 a, .inr b⟩
          · rintro ⟨l, a, b | b⟩
            · obtain ⟨d', j'⟩ := u
              injection b with b c; subst b c
              rw [lb] at a
              left; rw [show j = j' from Fin.ext (get_inj (ins_nodup _ (lab_nodup η _)) sp a)]
            · exact .inr ⟨l, (same_idx (List.suffix_cons _ _) (used_label_mem I.i4 b) _).1 a, b⟩
      · refine le_trans (le_of_eq ?_) (prob_nonneg _ _ _ _)
        simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add]
        refine tot_zero (fun η => OpenedBefore η ∧ ∀ d, (lab η d).length ≤ r) (fun e η w => ⟨(opened_cons.1 w.1).2,
          fun d => (lab_prefix (List.suffix_cons _ _) d).1.length_le.trans (w.2 d)⟩)
          (fun o η w => ind_neg fun v => w ⟨v.2.2.2, fun d => (lab_length_le η d).trans (v.2.2.1 d).1⟩) (by simp) (by simp)
          _ _ _ fun w => k ?_
        have c : asked η (.corrupt d) → x.1 ∈ lab η d := fun z =>
          ((opened_cons.1 w.1).1 d x rfl z).elim fun y v => used_label_mem I.i4 (x := (x.1, y)) v
        have w2 := w.2 d
        rw [lab, stp_ins c] at w2
        obtain ⟨i, b⟩ := List.getElem?_of_mem ((mem_ins (lab η d) x.1 _).2 (.inr rfl))
        exact ⟨c, ⟨i, lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 w2⟩, b⟩
    · obtain ⟨kn', θ', a, b, c, e, g⟩ := askAll_p G f sd (R := RB G r R' h) d (List.finRange r) kn
        (fun kn' => sim G m h T (nx (.inr (m d))) ((.corrupt d, .inr (m d)) :: η) kn') (fun o θ => Wins G f sd o θ ∧ True) θ ψ
      rw [a]
      have := ih (.inr (m d)) ((.corrupt d, .inr (m d)) :: η) θ' kn' ψ
        ⟨fun u k => b u ?_, fun u k => ?_, fun u x => by simpa [e, asked_cons, lab, SeedDerive.stp] using I.i3 u x,
          opened_cons.2 ⟨by simp, I.i4⟩⟩
      · simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
        exact this
      · rcases (asked_cons _ _ _).1 k with k | k
        · injection k with k; exact .inr ⟨k.symm, List.mem_finRange _⟩
        · exact .inl (I.i1 u k)
      · exact (asked_cons _ _ _).2 ((g u k).imp (fun z => by rw [z]) (I.i2 u))
    · have J := I.skip G sd (.inl y) (wrap G h (G.ans f sd (.ev y)))
      have := ih (wrap G h (G.ans f sd (.ev y))) _ ((.ev y, G.ans f sd (.ev y)) :: θ) kn ψ
        ⟨J.i1, by simpa [asked_cons] using J.i2, by simpa [asked_cons] using J.i3, J.i4⟩
      simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
      exact this
    · rw [ansL_kn G m h T f sd I.i1]
      simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using ih _ _ θ kn ψ (I.skip G sd _ _)
end HashSigs.SeedDerive.DerivedLayers
