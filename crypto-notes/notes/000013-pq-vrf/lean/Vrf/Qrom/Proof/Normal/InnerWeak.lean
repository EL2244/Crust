import Vrf.Qrom.Proof.Normal.InnerRows
/-! # Part (d) -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q X K α : Type} {R : Q → Type} {n r : ℕ}
variable {S : Scheme Q R} [Fintype S.In] [Nonempty S.In] [Fintype X] [Fintype S.Out] [Nonempty S.Out]
variable (g : (x : Q) → R x) (k : Fin n → S.PK)

/-! ## Random values, and values of random functions -/
/-- The game in which each request has its own uniform value. -/
def ideal (p : Prog _ (Rep X n S) α) : PMF α := (unif (Fin n × X → S.Out)).bind fun O => (Env.random fun _ => unif S.In).law
  (p.via (answer (fun x => pure (g x)) call fun e => pure (some (O e))))
/-- Hashes and values from one oracle of pairs. -/
def paired : (c : (Q ⊕ S.PK × X) ⊕ (Values S X n).Ask) → Prog (S.PK × X) (fun _ => S.In × S.Out) (Rep X n S c) :=
  answer (fun x => pure (g x)) (fun z => Prod.fst <$> call z) fun e => (fun y => some y.2) <$> call (R := fun _ => S.In × S.Out) (k e.1, e.2)
def pairs (U V : Type) : (Fin n × X → V) × (X → Fin n → U) ≃ (X → Fin n → U × V) where
  toFun y x i := (y.2 x i, y.1 (i, x))
  invFun O := (fun e => (O e.2 e.1).2, fun x i => (O x i).1)
  left_inv _ := rfl
  right_inv _ := rfl
theorem paired_ideal (hk : Injective k) (p : Prog _ (Rep X n S) α) :
    (Env.random fun _ => unif (S.In × S.Out)).law (p.via (paired g k)) = ideal g p := by
  rw [law_laid k, ← unif_map_equiv (pairs S.In S.Out), unif_prod, ideal]
  simp only [PMF.bind_map, PMF.bind_bind]
  congr 1; funext Y; rw [law_laid k]; congr 1; funext O
  rw [← law_renamed (ν := fun _ => unif S.In) (ν' := fun _ => unif (S.In × S.Out)) (m := fun _ => Prod.fst) injective_id fun _ => by
    exact ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_const]]
  simp only [comp, paired, via_answer, via_pure, via_map, via_call, laid_self hk, map_pure]
  congr 3; funext z
  simp only [laid]; cases holder k z.1 <;> rfl
def cells {P K : Type} (s : P → K) (U V : Type) [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] :
    (c : P ⊕ K × U) → PMF (SmallRange.Cell P U (fun _ : K => V) c) := (Hop.factoring U (fun _ => V) s true).ν
theorem paired_play (hk : Injective k) (p : Prog _ (Rep X n S) α) :
    (Env.random (cells Prod.fst S.In S.Out)).law
      ((p.via (paired g k)).via (SmallRange.factored Prod.fst)) =
    (unif (Fin n → S.In → S.Out)).bind fun G => play g k (fun i u => some (G i u)) p := by
  let V := Two (fun _ : S.PK × X => S.In) fun _ : Fin n × S.In => S.Out
  let q : Prog _ V α := p.via (answer (fun x => pure (g x)) (fun z => call (Sum.inl z))
    fun e => call (R := V) (Sum.inl (k e.1, e.2)) >>= fun u => some <$> call (R := V) (Sum.inr (e.1, u)))
  have := law_renamed (V := V) (V' := SmallRange.Cell (S.PK × X) S.In fun _ : S.PK => S.Out)
    (ν := laws (fun _ => unif S.In) fun _ => unif S.Out) (ν' := cells Prod.fst _ _)
    (e := Sum.map id fun c => (k c.1, c.2)) (m := fun | .inl _, v => v | .inr _, v => v)
    (injective_id.sumMap (hk.prodMap injective_id)) (fun z => by cases z <;> exact PMF.map_id _) q
  rw [← law_aside, (aside_unif _).env_law, Env.law_sample_seq] at this
  rw [← unif_map_equiv (Equiv.curry (Fin n) S.In S.Out), PMF.bind_map]
  refine (mix_eq (Quantum.Lifting.tabled_random _ _) fun t => ?_).trans (this.trans (congrArg _ (funext fun G => ?_)))
  · have e (c) : fixed t ((paired g k c).via (SmallRange.factored Prod.fst)) = .pure (Hop.eval t ((paired g k c).via (SmallRange.factored Prod.fst))) := by
      rcases c with (x | z) | e | a | p <;> first | rfl | exact a.elim | exact p.elim
    rw [via_via, fixed_via t _ _ e, via_via, fixed_via t _ _ fun c => (?_ : _ = PMF.pure (Hop.eval t ((paired g k c).via (SmallRange.factored Prod.fst))))]
    rcases c with (x | z) | e | a | p <;> first | rfl | exact a.elim | exact p.elim
  · simp only [q, via_answer, comp, play]; rfl
theorem le_of_toReal {p p' : PMF Prop} {c : ℝ} (hc : 0 ≤ c) (l : (mean p ind).toReal ≤ (mean p' ind).toReal + c) :
    mean p ind ≤ mean p' ind + .ofReal c := by
  rw [← ENNReal.ofReal_toReal (mean_ne_top p ind_le_one), ← ENNReal.ofReal_toReal (mean_ne_top p' ind_le_one),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc]
  exact ENNReal.ofReal_le_ofReal l
theorem ranges {P U V : Type} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] (s : P → K) {B : Attacker Unit P (fun _ => U × V) Bool}
    {q d h} (caps : B.Caps all 1 q d h) {p : Prog P (fun _ => U × V) Prop} (same : (B.shadow ()).Same ((decide ·) <$> p)) :
    let c := ENNReal.ofReal (Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card U))
    let a := (Env.random fun _ => unif (U × V)).law p
    let b := (Env.random (cells s U V)).law (p.via (SmallRange.factored s))
    mean a ind ≤ mean b ind + c ∧ mean b ind ≤ mean a ind + c := by
  intro c a b
  have rule (b) := Hop.factors P K U (fun _ => V) s B.shadow (.quantum q d h) _ b Fintype.card_pos le_rfl ((Hop.meets ..).2 _ _ _ _ caps)
  have val {Z : Type} {W : Z → Type} (ν) (f : (z : P) → Prog Z W (U × V)) (d : Unit → Bool) (hd : d () = true) : (lazy ν (Hop.play (pure ((), ())) (fun x u => (·, u) <$> f x)
      (fun b u => pure (b && d u)) B.shadow) (fun _ => none) true).toReal = (mean ((Env.random ν).law (p.via f)) ind).toReal := by
    rw [Hop.Rule.play_route f _ d hd, mean_ind_true, ← Env.Pr, Forced.pr_eq, ← via_map,
      ← (same.via f).lazy_eq]
    exact congrArg (fun p => (lazy ν p _ true).toReal) (bind_ret _)
  have e0 : (Hop.factoring U (fun _ => V) s false).chance B.shadow = (mean a ind).toReal :=
    ((Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B.shadow).2.1.trans (val _ call _ (by simp))).trans (by rw [via_self])
  have e1 : (Hop.factoring U (fun _ => V) s true).chance B.shadow = (mean b ind).toReal :=
    (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B.shadow).2.1.trans (val (cells s U V) (SmallRange.factored s) _ (by simp))
  have r0 := rule false
  have r1 := rule true
  simp only [Bool.not_false, Bool.not_true, e0, e1, Gains.quantum, Nat.cast_one, Nat.cast_zero, mul_one, one_mul, zero_add] at r0 r1
  exact ⟨le_of_toReal (by positivity) r0, le_of_toReal (by positivity) r1⟩
variable {A : Attacker _ _ (Rep X n S) Prop} {q d h : ℕ} (hA : A.Meets reading (Law.Plain all · 1) q d h)
include hA in
theorem small (hk : Injective k) : let c := ENNReal.ofReal (Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card S.In))
    let p := (unif (Fin n → S.In → S.Out)).bind fun G => play g k (fun i u => some (G i u)) (A.shadow k)
    mean (ideal g (A.shadow k)) ind ≤ mean p ind + c ∧ mean p ind ≤ mean (ideal g (A.shadow k)) ind + c := by
  let c : Code _ (Rep X n S) Prop Unit (fun _ : S.PK × X => S.In × S.Out) Bool :=
    ⟨Unit, fun _ => pure (k, ()), fun x s => (·, s) <$> paired g k x, fun a _ => pure (decide a)⟩
  have one (x) : Law.Plain all (paired (X := X) g k x) 1 ∧ Law.Calls all (paired g k x) (reading x).toNat := by
    rcases x with (x | z) | e | a | p
    exacts [⟨trivial, trivial⟩, ⟨⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩,
      ⟨⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, a.elim, p.elim]
  have caps := inside_caps hA (c := c) (fun x s _ => ⟨_, (one x).1, rfl⟩) (fun _ => trivial)
    (fun x s => Forced.calls_map _ _ _ _ (one x).2) fun _ _ => trivial
  have same : ((A.inside c).shadow ()).Same ((decide ·) <$> (A.shadow k).via (paired g k)) :=
    (inside_same hA (c := c) (fun _ _ _ => ⟨_, rfl⟩) ()).symm.trans (.of_eq (by
      refine (congrArg (· >>= _) (serve_still _ (A.shadow k) ())).trans ((bind_map_left ..).trans rfl)))
  simpa only [paired_ideal g k hk, paired_play g k hk] using ranges Prod.fst caps same

/-! ## The four games at a fixed table -/
variable (S n) in
abbrev keys : Prog Q R (Fin n → S.PK × S.SK) := each n fun _ => S.keygen
/-- The values under the keys k. -/
def worth (k : Fin n → S.PK × S.SK) (i : Fin n) (u : S.In) : Option S.Out := Hop.eval g (S.eval (k i).1 (k i).2 u)
omit [Fintype S.Out] [Nonempty S.Out] in
theorem start_fill {β : Type} (f : (Fin n → S.PK × S.SK) → Prog (Q ⊕ S.PK × X) (Hash R (S.PK × X) S.In) β) :
    fixed g (aside (fun _ => unif S.In) ((each n fun _ => left S.keygen) >>= f)) =
      (fixed g (keys n S)).bind fun k => (Env.random fun _ => unif S.In).law ((f k).via (Math.fill g)) := by
  rw [fixed_aside, via_bind, via_each]
  simp only [left_fill]
  rw [← via_each, law_fill]
theorem real_eq (plain : ∀ pk k u, NoDraw (S.eval pk k u)) (A : (Fin n → S.PK) → Prog _ (Rep X n S) Prop) :
    fixed g (aside (fun _ => unif S.In) ((Values S X n).bare.run A ())) =
      (fixed g (keys n S)).bind fun k => play g (fun i => (k i).1) (worth g k) (A fun i => (k i).1) := by
  have e : (Values S X n).bare.run A () = (each n fun _ => left S.keygen) >>= fun k => (A fun i => (k i).1).via (answer (fun x => left (call x))
      (fun z => right (call z)) fun e => (inner S X).eval (k e.1).1 (k e.1).2 e.2) := by
    refine (bind_map_left ..).trans ((bind_map_left ..).trans (bind_congr fun k => ?_))
    refine (congrArg (· >>= _) (serve_keep (h := (Values S X n).bare.host) ?_ _)).trans ((bind_map_left ..).trans (bind_pure _))
    rintro ((x | z) | e | a | p) <;> first | rfl | exact a.elim | exact p.elim
  rw [e, start_fill]; congr 1; funext k
  simp only [via_answer, play, via_bind, left_fill, right_fill, via_noDraw g (plain ..), via_call]
  rfl
theorem ideal_eq (fake : Prog Q R (Fin n → S.PK)) (A : (Fin n → S.PK) → Prog _ (Rep X n S) Prop) :
    fixed g (aside (fun _ => unif S.In) (((faked ((inner S X).system ((inner S X).lasting n)) (left fake)).game fun _ => unif S.Out).run A ())) =
      (fixed g fake).bind fun k => ideal g (A k) := by
  let M := (faked ((inner S X).system ((inner S X).lasting n)) (left fake)).game fun _ => unif S.Out
  let p : Prog ((Q ⊕ S.PK × X) ⊕ Fin n × X) (Two (Hash R (S.PK × X) S.In) fun _ => S.Out) Prop := left (left fake) >>= fun k =>
    (A k).via (answer (fun x => call (Sum.inl (Sum.inl x))) (fun z => call (Sum.inl (Sum.inr z))) fun e => some <$> call (Sum.inr e))
  have e : M.run A () = aside M.ν (p.via (sent Sum.inr fun _ y => y)) := by
    refine congrArg (aside M.ν) (Eq.trans ?_ (via_bind ..).symm)
    refine (bind_map_left ..).trans ((congrArg (· >>= _) (via_map ..)).trans ((bind_map_left ..).trans
      (congrArg₂ Prog.bind ?_ (funext fun k => Eq.trans ?_ (via_answer ..).symm))))
    · simp only [left, via_via, via_call]
      exact (via_via ..).trans (Eq.symm (via_via ..))
    · refine (congrArg (· >>= _) (serve_keep (h := M.host) ?_ _)).trans ((bind_map_left ..).trans (bind_pure _))
      rintro ((x | z) | e | a | p) <;> first | rfl | exact a.elim | exact p.elim
  have e' : (M.run A ()).Same _ := (Prog.Same.of_eq e).trans ((aside_sent (ν := fun _ => unif S.Out) (ν' := M.ν) Sum.inr_injective
    (fun _ => PMF.map_id _) p).trans (aside_unif p))
  refine ((same_aside _ e').fixed_eq g).trans ?_
  rw [fixed_aside, via_bind, via_sample, Env.law_sample_seq]
  simp only [ideal]
  rw [PMF.bind_comm]; congr 1; funext O
  rw [← law_fill]
  simp only [p, via_bind, via_answer]
  simp only [left, via_via, via_call]
  rfl
theorem bind_le (κ : PMF K) {a a' : K → PMF Prop} {c} (h : ∀ k, mean (a k) ind ≤ mean (a' k) ind + c) :
    mean (κ.bind a) ind ≤ mean (κ.bind a') ind + c := by
  rw [mean_bind, mean_bind, ← mean_add_const]; exact mean_mono _ fun k _ => h k
end Vrf.Qrom.Normal.Rows
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math Rows
open Common hiding right low map_bind
theorem weak_of (hS : Samples.Simulates) : Weak := by
  intro Q X R S _ _ _ _ _ n r E fake A q d h hE plain hA l t B
  refine ⟨?_, sim_meets hA l⟩
  let c : ℝ := 2 * (6 * (q + h : ℕ) ^ 2 / r)
  let c' : ℝ := Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card S.In)
  have hc : 0 ≤ c := by positivity
  have hc' : 0 ≤ c' := by positivity
  let D i := aside (fun _ => unif S.In) (B.shadow i)
  have w1 (g) : fixed g (do
      let k ← each n fun _ => S.keygen; let u ← sample (unif (Fin r → Fin n → S.In))
      D (fun i => (k i).1, ← each r fun j => each n fun i => (u j i, ·) <$> S.eval (k i).1 (k i).2 (u j i))) =
      (fixed g (keys n S)).bind fun k => (unif (Fin r → Fin n → S.In)).bind fun u =>
        fixed g (D (fun i => (k i).1, fun j i => (u j i, worth g k i (u j i)))) := by
    simp only [fixed_seq, fixed_sample]
    congr 1; funext k; congr 1; funext u
    rw [fixed_each_pure g _ (fun j i => (u j i, worth g k i (u j i))) fun j => fixed_each_pure g _ _ fun i => by
      rw [fixed_map, Hop.fixed_eval g (plain ..), PMF.pure_map]; rfl, PMF.pure_bind]
  have w0 (g) : fixed g (do
      let k ← fake; let u ← sample (unif (Fin r → Fin n → S.In)); let G ← sample (unif (Fin n → S.In → S.Out))
      D (k, fun j i => (u j i, some (G i (u j i))))) = (fixed g fake).bind fun k => (unif (Fin n → S.In → S.Out)).bind fun G =>
        (unif (Fin r → Fin n → S.In)).bind fun u => fixed g (D (k, fun j i => (u j i, some (G i (u j i))))) := by
    simp only [fixed_seq, fixed_sample]
    congr 1; funext k; exact PMF.bind_comm ..
  let bad (k : Fin n → S.PK × S.SK) := ¬ Injective fun i => (k i).1
  have a1 := pr_keyed hE hc bad (real_eq · plain A.shadow) w1 fun g k hk => (near g _ hA hS l (not_not.1 hk) _).1
  have a2 := pr_keyed hE hc bad w1 (real_eq · plain A.shadow) fun g k hk => (near g _ hA hS l (not_not.1 hk) _).2
  have a3 := pr_keyed hE (add_nonneg hc hc') (¬ Injective ·) (ideal_eq · fake A.shadow) w0 fun g k hk => by
    refine (small g k hA (not_not.1 hk)).1.trans ?_
    rw [ENNReal.ofReal_add hc hc', ← add_assoc]
    exact add_le_add (bind_le _ fun G => (near g _ hA hS l (not_not.1 hk) _).1) le_rfl
  have a4 := pr_keyed hE (add_nonneg hc' hc) (¬ Injective ·) w0 (ideal_eq · fake A.shadow) fun g k hk => by
    rw [ENNReal.ofReal_add hc' hc, ← add_assoc]
    refine le_trans ?_ (add_le_add (small g k hA (not_not.1 hk)).2 le_rfl)
    exact bind_le _ fun G => (near g _ hA hS l (not_not.1 hk) fun i u => some (G i u)).2
  have e : 24 * (t : ℝ) ^ 2 / r = c + c := by simp only [c, t]; ring
  have law (p) : (world E _ (unif S.In)).Pr p = E.Pr (aside (fun _ : S.PK × X => unif S.In) p) := by rw [world, Env.Pr, law_beside]; rfl
  have sum {a b u v x y : ℝ} (a1 : a ≤ u + x + c) (a2 : u ≤ a + x + c) (a3 : b ≤ v + y + (c + c')) (a4 : v ≤ b + y + (c' + c)) :
      |a - b| ≤ |u - v| + (c + c) + c' + x + y := abs_le.2 ⟨by linarith [neg_abs_le (u - v)], by linarith [le_abs_self (u - v)]⟩
  rw [System.Sim.delta, System.real, law, law, e]
  exact sum a1 a2 a3 a4
end Vrf.Qrom.Normal
