import Vrf.Ring.Quantum.Statement.Ciphered
import Vrf.Ring.Quantum.Proof.Trees.Wired
import Vrf.Qrom.Hide
import Vrf.Math.Lazy
import Common.Hops.Proof.Table
/-! # A random function is an injection, but for the points that collide -/
noncomputable section
namespace Vrf.Ring.Opened
open Vrf.Ring.Owned Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Vole Vrf.Vole.Count Fintype
open Quantum (Tabled)
open scoped ENNReal
section Coupling
variable {P S C : Type} [Fintype P] [Fintype S] [Fintype C] [Nonempty S] [Nonempty C] [Fintype (P × S → C)] [Fintype (P → Equiv.Perm C)] (e : S ↪ C)
/-- The function with the collisions of `f` and the values of `π`. -/
def mixed (f : P × S → C) (π : P → Equiv.Perm C) (x : P × S) : C := π x.1 (e (epsilon fun s => f (x.1, s) = f x))
omit [Fintype P] [Fintype S] in
theorem mixed_unif (Φ : (P × S → C) → ℝ≥0∞) :
    mean (unif (P → Equiv.Perm C)) (fun π => mean (unif (P × S → C)) fun f => Φ (mixed e f π)) = mean (unif (P × S → C)) Φ := by
  have ext (f : P × S → C) (p : P) : ∃ ρ : Equiv.Perm C, ∀ s, ρ (f (p, s)) = e (epsilon fun s' => f (p, s') = f (p, s)) := by
    have sp (c : Set.range fun s => f (p, s)) := epsilon_spec c.2
    obtain ⟨ρ, h⟩ := Equiv.Perm.exists_extending_pair (f := (Subtype.val : (Set.range fun s => f (p, s)) → C))
      (g := fun c => e (epsilon fun s' => f (p, s') = c.1)) Subtype.val_injective
      fun c c' k => Subtype.ext ((sp c).symm.trans ((congrArg (fun s => f (p, s)) (e.injective k)).trans (sp c')))
    exact ⟨ρ, fun s => h ⟨_, s, rfl⟩⟩
  choose ρ hρ using ext
  rw [mean_comm]
  have a (f) : mean (unif (P → Equiv.Perm C)) (fun π => Φ (mixed e f π)) = mean (unif (P → Equiv.Perm C)) fun π => Φ fun x => π x.1 (f x) := by
    rw [← mean_unif_equiv (Equiv.mulRight (ρ f)) fun π => Φ fun x => π x.1 (f x)]
    exact congrArg _ (funext fun π => congrArg Φ (funext fun x => congrArg (π x.1) (hρ f x.1 x.2).symm))
  simp only [a]
  rw [mean_comm]
  exact (congrArg _ (funext fun π : P → Equiv.Perm C => mean_unif_equiv (Equiv.piCongrRight fun x : P × S => π x.1) Φ)).trans (mean_const ..)
omit [Fintype P] [Fintype (P → Equiv.Perm C)] [Nonempty S] in
theorem twin_share (p : P) (s : S) :
    mean (unif (P × S → C)) (fun f => ind (∃ s', s' ≠ s ∧ f (p, s') = f (p, s))) ≤ .ofReal (card S / card C) := by
  simp only [show ∀ s', s' ≠ s ↔ s' ∈ Finset.univ.erase s by simp]
  refine (mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (((1 : ℕ) : ℝ≥0∞) / card C) fun s' hs => ?_).trans ?_)
  · have := congrArg (mean · fun f => ind (f (p, s') = f (p, s))) (Hop.Moment.unif_redraw (U := fun _ => C) (p, s') .pure)
    simp only [mean_bind, mean_pure] at this
    rw [← this]
    refine mean_le _ fun f _ => ?_
    simp only [update_self, Hop.Moment.upd_ne (show (p, s) ≠ (p, s') from fun k => Finset.ne_of_mem_erase hs (Prod.ext_iff.1 k).2.symm)]
    exact mean_unif_set {f (p, s)} 1 (by simp)
  · rw [nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_one, mul_one_div]
    gcongr
    exact Finset.card_le_univ _
omit [Fintype P] [Fintype S] [Fintype C] [Nonempty C] [Fintype (P × S → C)] [Fintype (P → Equiv.Perm C)] in
theorem mixed_alone {f : P × S → C} {p s} (h : ¬ ∃ s', s' ≠ s ∧ f (p, s') = f (p, s)) (π) :
    mixed e f π (p, s) = π p (e s) ∧ ∀ s', mixed e f π (p, s') = π p (e s) → s' = s := by
  have one (s') (k : f (p, s') = f (p, s)) : s' = s := by_contra fun n => h ⟨s', n, k⟩
  refine ⟨congrArg _ (congrArg e (one _ (epsilon_spec (p := fun s' => f (p, s') = f (p, s)) ⟨s, rfl⟩))), fun s' k => one _ ?_⟩
  have := epsilon_spec (p := fun t => f (p, t) = f (p, s')) ⟨s', rfl⟩
  rw [show epsilon _ = s from e.injective ((π p).injective k)] at this
  exact this.symm
end Coupling
section Worlds
variable {Z Z₁ G U α β : Type} {V : Z → Type} {V₁ : Z₁ → Type} {RG : G → Type} (E : Env G RG)
theorem absorb_law (E₁ : Env Z V) (p : Nizk.World RG V α) : (Core.beside E E₁).law p = E₁.law (.draw E.start (absorb E p)) := by
  have one (s T) : (lawWith (Core.beside E E₁).answer p (s, T)).map Prod.fst = (lawWith E₁.answer (absorb E p s) T).map Prod.fst := by
    induction p generalizing s T with
    | ret a => simp only [lawWith, absorb, PMF.pure_map]
    | draw p k ih => simp only [lawWith, absorb, PMF.map_bind, ih]
    | ask x k ih =>
      cases x <;> simp only [lawWith, absorb, Core.beside, PMF.map_bind, PMF.bind_map] <;>
        exact congrArg _ (funext fun r => ih r.1 _ _)
  simp only [Env.law, lawWith, Core.beside, PMF.bind_bind, PMF.bind_map, PMF.map_bind] at one ⊢
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun T => congrArg _ (funext fun s => one s T))
theorem law_table (μ : PMF U) (t : U → Table V) (p : Prog _ (Two V RG) α) :
    (Core.beside (Core.table μ t) E).law p = μ.bind fun u => E.law (p.via (Math.fill (t u))) := law_world E ⟨_, _, _, μ, t⟩ p
def below (r : (c : Z₁) → Prog Z V (V₁ c)) : (c : G ⊕ Z₁) → Prog _ (Two RG V) (Two RG V₁ c) | .inl x => .ask (.inl x) .ret | .inr c => own (r c)
theorem absorb_below (r : (c : Z₁) → Prog Z V (V₁ c)) (p : Nizk.World RG V₁ α) (s) : absorb E (p.via (below r)) s = (absorb E p s).via r := by
  have o {β} (q : Prog Z V β) (k : β → Nizk.World RG V α) (s) : absorb E ((own q).bind k) s = q.bind fun b => absorb E (k b) s := by
    induction q with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask z k ih => exact congrArg _ (funext ih)
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => cases x; exacts [congrArg _ (funext fun r => ih _ _), (o ..).trans (congrArg _ (funext fun b => ih b s))]
theorem side_law {E₁ : Env Z₁ V₁} {E₀ : Env Z V} {μ : PMF U} {r : U → (c : Z₁) → Prog Z V (V₁ c)}
    (h : ∀ q : Prog Z₁ V₁ α, E₁.law q = μ.bind fun u => E₀.law (q.via (r u))) (p : Prog _ (Two V₁ RG) α) :
    (Core.beside E₁ E).law p = μ.bind fun u => (Core.beside E E₀).law ((p.via swap).via (below (r u))) := by
  rw [law_swap, absorb_law, h]
  refine congrArg _ (funext fun u => ?_)
  rw [absorb_law, funext (absorb_below E (r u) _)]; rfl
end Worlds
section Leaves
variable (F : Whole)
abbrev Coms := LeafPlace F × F.Seed → F.Com
def leafAt (x : LeafPlace F × F.Seed) : Pt F.R F.X := .leaf x.1.1 x.1.2.1 x.1.2.2 x.2
abbrev Tp := (x : LeafPlace F × F.Seed) → F.S.Tape x.1.2.1
instance (x : LeafPlace F × F.Seed) : Finite (F.S.Tape x.1.2.1) := Finite.of_fintype (leafAt F x).Ans
instance : Fintype (Tp F) := .ofFinite _
instance : Nonempty (Tp F) := ⟨fun x => Classical.arbitrary (leafAt F x).Ans⟩
/-- The oracles with the commitments `f`. -/
def onto (f : Coms F) : (z : Pt F.R F.X) → Run F.X F.R z.Ans
  | .leaf σ i j s => .ask (.leaf σ i j s) fun t => .ret (f ((σ, ⟨i, j⟩), s), t.2)
  | z => call z
def pick (f : Coms F) (c : Inverse F.ops) : F.Seed := if h : ∃ s, f ((c.1, c.2.1), s) = c.2.2 then h.choose else default
def opening (f : Coms F) : (c : Pt F.R F.X ⊕ Inverse F.ops) → Prog _ (Pt.Ans (R := F.R) (X := F.X)) (WithInverse F c)
  | .inl z => onto F f z | .inr c => .ret (pick F f c)
theorem onto_plain (f z) : NoDraw (onto F f z) := by cases z <;> exact fun _ => trivial
theorem onto_law {α} (p : Prog _ Pt.Ans α) : (Env.random Pt.law).law p = (unif (Coms F)).bind fun f => (Env.random Pt.law).law (p.via (onto F f)) := by
  let put (T : Tp F) : Tab (Pt.Ans (R := F.R) (X := F.X)) := fun | .leaf σ i j s => some (T ((σ, ⟨i, j⟩), s)) | _ => none
  have one (p : Prog _ Pt.Ans α) : (Env.random Pt.law).law p = (unif (Tp F)).bind fun T => (Env.random Pt.law).law (p.via (Lazy.fill (put T))) := by
    simp only [← Lazy.lazy_filled]
    rw [Env.law_random]
    let _ : Fintype ((x : _) → (leafAt F x).Ans) := (inferInstance : Fintype (Tp F))
    have : Nonempty ((x : _) → (leafAt F x).Ans) := (inferInstance : Nonempty (Tp F))
    let _ (x : LeafPlace F × F.Seed) : Fintype (leafAt F x).Ans := inferInstance
    have (x : LeafPlace F × F.Seed) : Nonempty (leafAt F x).Ans := inferInstance
    refine (Hop.Moment.fill_all (e := leafAt F) (ν := Pt.law) (T := fun _ => none) (fun x y k => ?_) (fun _ => rfl) (fun _ => rfl) put (fun _ _ => rfl) (fun T z k => ?_) p).symm
    · obtain ⟨⟨_, _, _⟩, _⟩ := x; obtain ⟨⟨_, _, _⟩, _⟩ := y; cases k; rfl
    · cases z <;> first | rfl | exact (k ((_, ⟨_, _⟩), _) rfl).elim
  let sw : Coms F × Tp F ≃ Coms F × Tp F := Involutive.toPerm (fun u => (fun x => (u.2 x).1, fun x => (u.1 x, (u.2 x).2))) fun _ => rfl
  have two (f T) : (p.via (onto F f)).via (Lazy.fill (put T)) = p.via (Lazy.fill (put (sw (f, T)).2)) := by
    rw [via_via]; congr 1; funext z; cases z <;> rfl
  refine ext_mean fun φ => ?_
  simp only [fun f => one (p.via (onto F f)), two, mean_bind]
  rw [← mean_unif_prod fun u : Coms F × Tp F => mean ((Env.random Pt.law).law (p.via (Lazy.fill (put (sw u).2)))) φ,
    mean_unif_equiv sw fun u => mean ((Env.random Pt.law).law (p.via (Lazy.fill (put u.2)))) φ, mean_unif_prod, one p, mean_bind]
  exact (mean_const ..).symm
theorem inverting_law {α} (q : Prog _ (WithInverse F) α) :
    (inverting F).law q = (unif (Coms F)).bind fun f => (Env.random Pt.law).law (q.via (opening F f)) := by
  rw [inverting, under_law, onto_law F]
  refine congrArg _ (funext fun f => Normal.mix_eq (Quantum.Lifting.tabled_random ..) fun g => ?_)
  rw [via_via]
  refine Lazy.fixed_via_congr g (fun c => ?_) q
  rcases c with z | c
  · exact congrArg _ (via_call ..)
  · refine (fixed_eq_val g (p := (invertCom F.ops c).via (onto F f)) (noDraw_via (onto_plain F f)
      (noDraw_map _ (noDraw_all fun _ => (F.small.leaf ..).1)))).trans (congrArg PMF.pure ?_)
    simp only [invertCom, val_via, val_map, val_all]; rfl
variable (e : F.Seed ↪ F.Com)
def blocks (π : LeafPlace F → Equiv.Perm F.Com) : Coms F := fun x => π x.1 (e x.2)
theorem keyed_law {α} (q : Prog _ (WithInverse F) α) :
    (keyedLeaves F e).law q = (unif (LeafPlace F → Equiv.Perm F.Com)).bind fun π => (Env.random Pt.law).law (q.via (opening F (blocks F e π))) := by
  have st {A : Type} (i j : Fintype A) [Nonempty A] : @unif A i _ = @unif A j _ := by rw [Subsingleton.elim i j]
  rw [keyedLeaves, under_law, Core.idealCipher, law_table, st _ inferInstance]
  refine congrArg _ (funext fun π => ?_)
  rw [via_via]; congr 2; funext c
  rcases c with z | c
  · cases z <;> rfl
  · refine congrArg Prog.ret ?_
    have : (fun s => e s = (π (c.1, c.2.1)).symm c.2.2) = fun s => blocks F e π ((c.1, c.2.1), s) = c.2.2 :=
      funext fun s => propext (Equiv.eq_symm_apply _)
    change (if h : ∃ s, e s = (π (c.1, c.2.1)).symm c.2.2 then h.choose else default) = _
    simp only [pick, ← this]
/-- The two tables differ at the point. -/
def Differ (f f' : Coms F) : Pt F.R F.X ⊕ Inverse F.ops → Prop
  | .inl (.leaf σ i j s) => f ((σ, ⟨i, j⟩), s) ≠ f' ((σ, ⟨i, j⟩), s)
  | .inl _ => False
  | .inr c => pick F f c ≠ pick F f' c
theorem opening_eq {f f' c} (h : ¬ Differ F f f' c) : opening F f c = opening F f' c := by
  rcases c with z | c
  · cases z <;> first | rfl | simp only [opening, onto, not_not.1 h]
  · exact congrArg Prog.ret (not_not.1 h)
theorem differ_share (π c) : mean (unif (Coms F)) (fun f => ind (Differ F (mixed e f π) (blocks F e π) c)) ≤ .ofReal (card F.Seed / card F.Com) := by
  have use (p s) (h : ∀ f, (mixed e f π (p, s) = π p (e s) ∧ ∀ s', mixed e f π (p, s') = π p (e s) → s' = s) →
      ¬ Differ F (mixed e f π) (blocks F e π) c) := le_trans (mean_ind_mono (unif (Coms F)) fun f _ k => by_contra fun n => h f
        (mixed_alone e n π) k) (twin_share p s)
  rcases c with z | c
  · cases z with
    | leaf σ i j s => exact use (σ, ⟨i, j⟩) s fun f k n => n k.1
    | _ => simp [Differ]
  · by_cases h : ∃ s, blocks F e π ((c.1, c.2.1), s) = c.2.2
    · refine use (c.1, c.2.1) h.choose fun f k n => n ?_
      have h' : ∃ s, mixed e f π ((c.1, c.2.1), s) = c.2.2 := ⟨_, k.1.trans h.choose_spec⟩
      rw [pick, pick, dif_pos h, dif_pos h']
      exact k.2 _ (h'.choose_spec.trans h.choose_spec.symm)
    · refine (mean_le _ fun f _ => (ind_neg fun n => n ?_).le).trans zero_le
      rw [pick, pick, dif_neg h, dif_neg fun ⟨s, k⟩ => h ⟨epsilon _, k⟩]
end Leaves
theorem ciphered : Ciphered := by
  intro F e W G α RG E B φ j q d h tb c ε
  let Pm := LeafPlace F → Equiv.Perm F.Com
  let μ : PMF ((W.Ω × Pm) × Coms F) := W.μ.bind fun ω => (unif Pm).bind fun π => (unif (Coms F)).map ((ω, π), ·)
  let H (ω : W.Ω) (f : Coms F) (x : W.Z ⊕ _ ⊕ G) : Prog _ (Two RG (Pt.Ans (R := F.R) (X := F.X))) (Two W.R (Two (WithInverse F) RG) x) :=
    ((Math.fill (W.g ω) x).via swap).via (below (opening F f))
  let dif (w : (W.Ω × Pm) × Coms F) : W.Z ⊕ (Pt F.R F.X ⊕ Inverse F.ops) ⊕ G → Prop
    | .inr (.inl c) => Differ F (mixed e w.2 w.1.2) (blocks F e w.1.2) c | _ => False
  let E' := Core.beside E (.random (Pt.law (R := F.R) (X := F.X)))
  have tb' : Tabled E' Qrom.all := Normal.tabled_beside tb _
  have ε0 : 0 ≤ ε := by positivity
  have hid := hidden.2.1 _ _ _ _ Unit _ _ E' μ Prod.fst (fun _ => pure ()) (fun k x s => (·, s) <$> H k.1 (blocks F e k.2) x)
    (fun x u => (·, u) <$> H u.1.1.1 (mixed e u.1.2 u.1.1.2) x) (fun u x => pure (dif u.1 x)) Qrom.all onMiddle (fun _ => .ofReal ε) ε ε0 tb'
    (mean_const ..).le fun k g s x _ _ => by
      simp only [μ, mean_bind, mean_map, ← mean_mul, Math.fixed_pure]
      refine mean_mono _ fun ω _ => mean_mono _ fun π _ => ?_
      rw [mean_mul, mean_const, mul_comm]
      refine mul_le_mul_left (le_trans (mean_mono _ fun f _ => ((mean_ind_true _).symm.trans (mean_pure ..)).le) ?_) _
      rcases x with z | c | x
      exacts [by simp [dif], differ_share F e π c, by simp [dif]]
  have pH (ω f x) : NoDraw (H ω f x) := by
    rcases x with z | (z | c) | x
    exacts [trivial, noDraw_bind (plain_own (onto_plain F f z)) fun _ => trivial, trivial, fun _ => trivial]
  have eH (w x) (k : ¬ dif w x) : H w.1.1 (mixed e w.2 w.1.2) x = H w.1.1 (blocks F e w.1.2) x := by
    rcases x with z | c | x
    exacts [rfl, congrArg (fun p => (own p).bind .ret) (opening_eq F k), rfl]
  have key := (fun ok => hides.1 _ _ α _ _ _ E' B (by exact fun a u => pure (φ u.1.1.1 a)) Qrom.all onMiddle j q d h ε ε0 tb' ok hid c)
    (by
      refine ⟨fun b x s _ => ?_, fun _ _ => by exact trivial, fun g x s k => ?_⟩
      · cases b; exacts [⟨_, pH .., Functor.map_map ..⟩, ⟨_, pH .., rfl⟩]
      have : ¬ dif s.1 x := k.elim (fun k => by rcases x with z | c | x; exacts [id, (k.2 rfl).elim, id]) fun k => (Normal.pure_inj k).mp
      refine congrArg (fixed g) (Eq.trans ?_ (Eq.symm (?_ : _ = (·, s) <$> H s.1.1.1 (blocks F e s.1.1.2) x)))
      exacts [congrArg ((·, s) <$> ·) (eH _ _ this), Functor.map_map ..])
  replace key := key.1
  rw [Normal.event_none _ _ _ fun _ _ k => (k rfl).elim, add_zero] at key
  have ch (T : (W.Ω × Pm) × Coms F → Coms F) (host) (hh : ∀ x u, host x u = (·, u) <$> H u.1.1.1 (T u.1) x) :
      E'.Pr (do let r ← B.serve host (← (do let w ← sample μ; pure (w, ← (pure () : Prog _ _ Unit)))); pure (φ r.2.1.1.1 r.1)) =
      ((μ.bind fun w => E'.law ((φ w.1.1 <$> B).via (H w.1.1 (T w)))) True).toReal := by
    rw [← Env.law_sample_seq, Env.Pr]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    congr 4; funext w
    have : B.serve host (w, ()) = (·, (w, ())) <$> B.via (H w.1.1 (T w)) := by
      clear key c
      induction B with
      | ret => rfl
      | draw _ _ ih => exact congrArg (Prog.draw _) (funext ih)
      | ask x k ih =>
        change (host x _).bind _ = Prog.bind (Prog.bind (H _ _ x) _) _
        rw [hh, Law.map_bind, Law.bind_assoc]; exact congrArg _ (funext ih)
    rw [this, bind_map_left, via_map]; rfl
  convert key using 1
  · refine Eq.trans ?_ (ch (fun w => mixed e w.2 w.1.2) _ fun _ _ => rfl).symm
    simp only [chanceBy, ← law_fill, side_law E (inverting_law F), μ, H, ← via_via, ← mean_ind_true, mean_bind, mean_map]
    congr 2; funext ω
    exact (mixed_unif e fun f => mean (E'.law ((((φ ω <$> B).via (Math.fill (W.g ω))).via swap).via (below (opening F f)))) ind).symm
  · refine Eq.trans ?_ (ch (fun w => blocks F e w.1.2) _ fun _ _ => Functor.map_map ..).symm
    simp only [chanceBy, ← law_fill, side_law E (keyed_law F e), μ, H, ← via_via, ← mean_ind_true, mean_bind, mean_map, mean_const]
    rfl
theorem close_le {p p' ε q d h : ℝ} (hp : 0 ≤ p) (h0 : 0 ≤ ε) (c : Quantum.Textbook.Close p p' (2 * √(q * d * ε)) (h * ε)) :
    p ≤ (√p' + √(Core.work q d h * ε)) ^ 2 := by
  rw [work_mul h0, Real.sqrt_sq (by positivity), ← Real.sq_sqrt hp]
  have : √(p' + h * ε) ≤ √p' + √(h * ε) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have a := Real.sq_sqrt' (x := p'); have b := Real.sq_sqrt' (x := h * ε)
    nlinarith [le_max_left p' 0, le_max_left (h * ε) 0, mul_nonneg (Real.sqrt_nonneg p') (Real.sqrt_nonneg (h * ε))]
  have := c.2.1
  gcongr; linarith
theorem keyed_tabled (F : Whole) (e) : Tabled (keyedLeaves F e) Qrom.all :=
  under_tabled (Normal.tabled_beside (hides.2.2 _ _ _ _ fun _ _ _ => ⟨_, rfl⟩) _) fun c => by
    rcases c with z | c
    · cases z <;> first | exact fun _ => trivial | exact fun _ _ => trivial
    · exact fun _ => trivial
set_option exponentiation.threshold 600 in
theorem keyedFinders : KeyedFinders := by
  intro S X M Y _ _ _ W₀ L e P q d h n small sh c R O E E' lift
  have op := (wiredOpens S X M W₀ small).1
  have pl : R.Plain := ⟨fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ π => (Brief.ite ((S.whole X M).small.verify _ π) (.pure _ _)).1⟩
  have lf := ((rootedLifts _ _ X M _ Y ⟨R, L, O, .random Pt.law, _, _, pl, op, Quantum.Lifting.tabled_random ..⟩ P 1 q d h n sh).2.2.1 c).2
  have eE : E = Core.beside (inverting (S.whole X M)) (Scheme.outerHash X Ring.Block Y) :=
    congrArg (fun r => Core.beside (answeredBy _ r) _) (funext fun | .inl _ => rfl | .inr _ => rfl)
  have main {α} {B : O.Finder Y α} (φ : _ → α → Prop) (k : Counted Qrom.all O.onProof 1 q d (h + n * (S.nv X M + leafCount S.G)) B) :
      (chanceBy _ E fun ω => φ ω <$> B) ≤ lift (chanceBy _ E' fun ω => φ ω <$> B) := by
    have := ciphered (S.whole X M) e _ _ α _ (Scheme.outerHash X Ring.Block Y) B φ 1 q d _ (Quantum.Lifting.tabled_random ..)
      (counted_mark (fun | .inr (.inl _), _ => rfl) k)
    simp only [Nat.cast_one, one_mul] at this
    rw [eE]
    refine (close_le ENNReal.toReal_nonneg (by positivity) this).trans_eq ?_
    erw [small.seed, small.com]
    rw [show ((2 ^ 128 : ℕ) : ℝ) / (2 ^ 256 : ℕ) = 1 / 2 ^ 128 by norm_num, mul_one_div]
    simp only [lift, Nat.cast_add, Nat.cast_mul]; rfl
  exact ⟨Normal.tabled_beside (keyed_tabled (S.whole X M) e) _, main _ lf.1, main _ lf.2⟩
theorem cipherLift : CipherLift := fun F e =>
  have one (c) : Reads Qrom.all Qrom.all (byCipher F e c) 2 := by
    rcases c with z | c
    · cases z <;> first | exact ⟨rfl, one_le_two, fun _ => trivial⟩ | exact ⟨rfl, one_le_two, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · exact ⟨rfl, one_le_two, fun _ => trivial⟩
  ⟨one, fun _ _ _ _ _ _ c => c.via (k := 2) one⟩
end Vrf.Ring.Opened
