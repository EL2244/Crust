import Vrf.Qrom.Proof.Normal.TreesReal
import Vrf.Qrom.Proof.Normal.TreesWhole
/-! # Requests in superposition, with proofs -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
open Nizk (Ask Asker)
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {S : System Q R} {Sh : Shape}
  {Rl : Rel Sh.K Sh.Wit Sh.Pad} {X : Subject S Rl} {Γ : Prover Rl V} {t n : ℕ}

theorem near_bad {l : PMF α} {f f' : α → PMF Prop} (B : α → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, ¬ B a → |(f a True).toReal - (f' a True).toReal| ≤ c) :
    (l.bind f True).toReal ≤ (l.bind f' True).toReal + (l.map B True).toReal + c := by
  have a := near_bind (l := l) (f := f) (f' := fun a => if B a then f a else f' a) hc fun a => by
    split_ifs with e; exacts [by simpa using hc, h a e]
  have b := toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    (bad_bind (l := l) (f := fun a => if B a then f a else f' a) (f' := f') B fun a e => if_neg e)
  have : (l.bind (fun a => .pure (B a)) True).toReal = (l.map B True).toReal := rfl
  linarith [(abs_le.1 a).2]
theorem random_cells {C : Type} [Fintype C] (μ : PMF β) (p : Prog C (fun _ => β) α) :
    (Env.random fun _ => μ).law p = (Subgaussian.pi fun _ => μ).bind fun r => fixed r p := by
  obtain ⟨τ, e, -, law, -⟩ := randomTable C (fun _ => β) fun _ => μ
  rw [law, Math.law_table, show τ = Subgaussian.pi fun _ => μ from PMF.ext e]; rfl
theorem answered (E : Env Q R) (x : Q) : Nonempty (R x) := ⟨(E.answer x E.start.support_nonempty.some).support_nonempty.some.1⟩
theorem gap_le (fair : X.Fair t) (good : Γ.Good n) (once : Prop) {c : ℝ} (hc : 0 ≤ c) {j q d h : ℕ}
    (zk : ∀ (wit : Vole.Wits Rl Nothing) p, wit.Valid → Vole.Plays j q d h (card X.C) p →
      |(Nizk.rom .closed Γ.ν).Pr (do let κ ← sample Γ.keys; p.via (Vole.proving wit (Γ.prove κ))) -
        (Nizk.rom .closed Γ.ν).Pr ((Γ.T.simulate once p).via wit.answer)| ≤ c)
    {E : Env Q R} (hE : Tabled E all) {A : (proved X Γ).Player Prop} (u : ∀ k, Counted open' onHash j q d h (A k)) :
    |(proved X Γ).real (beside E (.random Γ.ν)) A - S.real E ((nearby X Γ).run A)| ≤ c + E.Pr X.flawed := by
  have := answered E
  have := replies X Γ
  let x (g) (y : S.Pub × S.σ) := fixed g (aside Γ.ν (sample Γ.keys >>= fun κ =>
    (A y.1).serve (proved X Γ).bare.host (y.1, y.2, κ) >>= fun r => pure r.1))
  let x' (g) (y : S.Pub × S.σ) := fixed g (aside (nearby X Γ).ν
    ((A y.1).serve (Law.nest (nearby X Γ).host (beneath (Own X Γ) S.bare.host)) (y.1, y) >>= fun r => pure r.1))
  have real (g) : fixed g (aside Γ.ν ((proved X Γ).bare.run A ())) = (fixed g S.start).bind (x g) := by
    refine (congrArg (fun p => fixed g (aside _ p)) ?_).trans ((congrArg _ (aside_left ..)).trans (Math.fixed_seq ..))
    simp only [Code.run, System.bare, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
  have near (g) : fixed g (S.bare.run ((nearby X Γ).run A) ()) = (fixed g S.start).bind (x' g) :=
    (congrArg _ (bind_map_left ..)).trans ((Math.fixed_seq ..).trans (congrArg _ (funext fun y : S.Pub × S.σ =>
      congrArg (fixed g) (layer_serve (nearby X Γ) A y.1 y.1 rfl (fun _ _ => rfl) _ _))))
  have rom (p : Nizk.World Nothing V Prop) : (Nizk.rom .closed Γ.ν).Pr p =
      ((Env.random Γ.ν).law (p.via (Math.fill fun _ => ())) True).toReal := by
    rw [Env.Pr, Nizk.rom_law, Env.closed, Env.law_fixed, Math.fixed_aside]
  have key (g y) (ok : ¬ ¬ Sound X g y) : |(x g y True).toReal - (x' g y True).toReal| ≤ c := by
    have := zk _ _ (valid (not_not.1 ok)) (plays_asking g y (u y.1))
    rw [rom, rom] at this
    refine (congrArg₂ (fun a b : PMF Prop => |(a True).toReal - (b True).toReal|) ?_ ?_).trans_le this
    · refine (Math.fixed_aside ..).trans (mix_eq (Quantum.Lifting.tabled_random ..) fun w => ?_)
      rw [Math.fixed_fill, Math.fixed_fill, Math.fixed_seq, Math.fixed_seq, Math.fixed_sample, Math.fixed_sample]
      exact congrArg _ (funext fun κ => (real_eq fair good g y _ w κ).symm)
    · refine (Math.fixed_aside ..).trans ((random_aside Γ.ν (fun _ : X.C => Γ.cell) (nearby X Γ).ν (fun _ => rfl) (fun _ => rfl) _).symm.trans
        (mix_eq (Quantum.Lifting.tabled_random ..) fun w => ?_))
      rw [Math.fixed_fill, ideal_eq fair good g y _ w once (not_not.1 ok)]
      exact (Math.fixed_aside ..).trans ((random_cells ..).trans
        (congrArg _ (funext fun r => (Math.fixed_fill ..).trans (by exact Math.fixed_fill ..))))
  have T := ((tabling _ Empty Unit _ Nothing E fun _ => pure ()).2 hE).2.2
  have a := T (aside Γ.ν ((proved X Γ).bare.run A ())) (S.bare.run ((nearby X Γ).run A) ()) X.flawed c hc fun g => by
    rw [real, near, fixed_flawed g fair]; exact near_bad _ hc (key g)
  have b := T (S.bare.run ((nearby X Γ).run A) ()) (aside Γ.ν ((proved X Γ).bare.run A ())) X.flawed c hc fun g => by
    rw [real, near, fixed_flawed g fair]; exact near_bad _ hc fun y e => (abs_sub_comm _ _).trans_le (key g y e)
  rw [System.real, System.real, beside_pr]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem simulated (runs : Vole.WholeRuns) : Simulated := fun Q U _ R S F e owner X t E A j q d h form fair hE u => by
  have stuck : 0 ≤ (whole F e owner).F.stuck := ENNReal.toReal_nonneg
  refine gap_le fair (good_whole F e owner form) F.co.once (by unfold price; positivity) (fun wit p v pl => ?_) hE u
  refine (runs F e form.1 form.2.1 Empty U Nothing .closed wit owner p j q d h _ (Math.steady_fixed _) v pl nofun).trans_eq ?_
  obtain ⟨d, sa⟩ : ∃ d, F.sa = .direct d := by have := form.2.1; revert this; cases F.sa <;> simp
  obtain ⟨r, κ, co⟩ : ∃ r κ, F.co = .keyed r κ := by have := form.2.2; revert this; cases F.co <;> simp
  have load : F.co.load = 1 / card F.z.Key := by rw [co]; rfl
  have meet (n W) : Vole.meet F.sa F.co n W = 0 := by rw [sa, co]; exact add_zero _
  simp only [load, meet, add_zero, mul_one_div]
  rfl
theorem nearby_holds : Nearby := fun _ _ _ _ _ _ F e owner _ _ form fair =>
  have := form.1.2.2.1
  have good := good_whole F e owner form
  ⟨pointwise_nearby fair good, fun _ _ _ _ _ => ⟨played_nearby fair good, counted_nearby fair good⟩⟩
theorem ideal : Ideal := fun _ _ _ _ _ F e owner _ _ _ _ _ form fair still =>
  ⟨still_simulator fair (good_whole F e owner form) still, fun _ A hE => ideal_law still hE A⟩

section Page
theorem counted_less {a o m : Q → Bool} (hm : ∀ x, m x → o x) {p : Prog Q R α} {j q d h} (c : Counted a o j q d h p) :
    Counted a m j q d h p := by
  have less {β} {f : Prog Q R β} {j} (u : Reads a o f j) : Reads a m f j := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact u
    | ask x k ih =>
      have : (m x).toNat ≤ (o x).toNat := by have := hm x; cases h1 : m x <;> cases h2 : o x <;> simp_all
      exact ⟨u.1, this.trans u.2.1, fun r => (ih r (u.2.2 r)).mono (by omega)⟩
  obtain ⟨B, u, e⟩ := c
  exact ⟨B, ⟨u.1, fun i => (caps_mark (u.2 i) hm).mono (fun _ => less) le_rfl le_rfl le_rfl⟩, e⟩
variable {J Y En : Type} [Finite J] [Finite En] [Finite S.Out] (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
/-- Both reductions on the outer hash make one call below for a call. -/
theorem counted_outer [ne : ∀ c, Nonempty (Two R S.Reply c)] {o o'} (hx : ∀ x, (o' (.inl x)).toNat ≤ if o (.inl (.inl x)) then 1 else 0)
    (he : ∀ e, (o' (.inr (.output (cell e)))).toNat ≤ if o (.inr (.output e)) then 1 else 0)
    (hp : ∀ p, (o' (.inr (.peek p))).toNat ≤ if o (.inr (.peek p)) then 1 else 0) (ha : ∀ a, o' (.inr (.act a)) = false)
    {A : (hashed S Y cell name).Player Prop} {j q d h} (i) (u : Counted open' o j q d h (A i)) :
    Counted open' o' j q d h ((toValues cell name μ).run A i) ∧ Counted open' o' j q d h ((toRandom cell name μ).run A i) := by
  have : ∀ c, Nonempty (Two (Hash R (J × S.Out) Y) (hashed S Y cell name).Reply c) := by
    rintro ((x | z) | e | a | p)
    exacts [ne (.inl x), ⟨μ.support_nonempty.some⟩, ⟨none⟩, ne (.inr (.act a)), ne (.inr (.peek p))]
  have v := (plays S.Pub _ _ _ _ _ _ _ _ _).2.2.2.1 _ u
  have fin {p : S.Player Prop} (w : Played open' o' (j * 1) q d (0 + 0 + 0 + 1 * h) p) : Counted open' o' j q d h (p i) := by
    simpa only [zero_add, mul_one, one_mul] using ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ w).1 i
  constructor
  · refine fin (p := (toValues cell name μ).run fun _ => A i) (layered _ _ _ _ _ _ _ _ _ _ _ _ _ _ j q d h 1 0 0 0 v
      (.inl (inferInstanceAs (Finite (J × S.Out)))) ?_ (fun _ => own_zero ?_ ..) fun _ _ => trivial)
    · rintro ((x | z) | e | a | p) s m <;> first | exact (Bool.false_ne_true m).elim | refine ⟨_, ?_, rfl⟩
      exacts [⟨rfl, hx x, fun _ => trivial⟩, ⟨rfl, Nat.zero_le _, fun _ => trivial⟩,
        ⟨rfl, he e, fun | none => trivial | some _ => ⟨rfl, Nat.zero_le _, fun _ => trivial⟩⟩, ⟨rfl, hp p, fun _ => trivial⟩]
    · rintro ((x | z) | e | a | p) s m <;> first | exact (m rfl).elim | exact ⟨(congrArg _ (ha a)).le, fun _ => trivial⟩
  · refine fin (p := (toRandom cell name μ).run fun _ => A i) (layered _ _ _ _ _ _ _ _ _ _ _ _ _ _ j q d h 1 0 0 0 v
      (.inl (inferInstanceAs (Finite ((J × S.Out) ⊕ En)))) ?_ (fun _ => own_zero ?_ ..) fun _ _ => trivial)
    · rintro ((x | z) | e | a | p) s m <;> first | exact (Bool.false_ne_true m).elim | refine ⟨_, ?_, rfl⟩
      exacts [⟨rfl, hx x, fun _ => trivial⟩, ⟨rfl, Nat.zero_le _, fun _ => trivial⟩,
        ⟨rfl, he e, fun | none => trivial | some _ => ⟨rfl, Nat.zero_le _, fun _ => trivial⟩⟩, ⟨rfl, hp p, fun _ => trivial⟩]
    · rintro ((x | z) | e | a | p) s m <;> first | exact (m rfl).elim | exact ⟨(congrArg _ (ha a)).le, fun _ => trivial⟩
end Page
theorem page (runs : Vole.WholeRuns) : Page := by
  intro Q U J Y En _ _ _ R S _ F e owner X t cell name μ M η k E ε j q d h form fair still nd shut hE hε spread Γ P E' W m A B₀ B₁ L
  have := answered E
  have := replies X Γ
  have := form.1.2.2.1
  have good := good_whole F e owner form
  obtain ⟨still', same⟩ := ideal Q U R S F e owner X t M η k form fair still
  refine ⟨fun u => ?_, fun i u => ?_⟩
  · have c := fun i => counted_outer (S := P) cell name μ (o' := onHash) (by rintro (x | z) <;> first | exact Nat.zero_le _ | exact le_rfl)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => rfl) i (u i)
    have delta (B) (c : ∀ i, Counted open' onHash j q d h (B i)) :
        (simulator X Γ M).delta E' η B ≤ price F e owner W (card X.C) + E.Pr X.flawed + M.delta E η (L.run B) := by
      have := simulated runs Q U R S F e owner X t E B j q d h form fair hE c
      rw [System.Sim.delta, System.Sim.delta, same E B hE]
      exact (abs_sub_le _ _ _).trans (add_le_add this le_rfl)
    have top := (superposed _ J Y En _ P cell name μ (simulator X Γ M) η _ E' ε A j q d h still'
      (fun c s => Vole.noDraw_via (by rintro ((x | z) | e) <;> exact fun _ => trivial) (nd c s.2)) (tabled_beside hE _) hε spread
      fun i => counted_less (by rintro ((x | z) | c) m <;> first | rfl | cases m) (u i)).2.1 shut
    have clash' : clash (S := P) name (simulator X Γ M) E' η = clash name M E η := (same E _ hE).trans
      (congrArg (fun B => E.Pr ((M.game η).run B ())) (funext fun _ => rfl))
    have a := delta B₀ fun i => (c i).1
    have b := delta B₁ fun i => (c i).2
    rw [clash'] at top
    linarith
  · have c := counted_outer (S := P) cell name μ (o' := open') (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) i u
    exact ⟨counted_nearby fair good i c.1, counted_nearby fair good i c.2⟩
end Vrf.Qrom.Normal.Trees
