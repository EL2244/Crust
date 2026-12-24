import Vrf.Ring.Proof.SharedModel
import Vrf.Ring.Proof.HonestSecret
/-! # The real game, the ideal world of part 3 and the simulator's game as means over tables -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
theorem beside_law {Q Z α : Type} {R : Q → Type} {V : Z → Type} (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p : Prog _ (Two R V) α) :
    (Core.beside E (.random ν)).law p = E.law (aside ν p) := by
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun s => ?_))
  refine (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans ((PMF.pure_bind ..).trans ?_)
  have e (c : Q ⊕ Z) (u : Tab V × E.σ) : (under E.answer (keeps ν) c u).map (fun r => (r.1, r.2.swap)) =
      (Core.beside E (.random ν)).answer c u.swap := by
    rcases c with x | z
    · rw [keeps_inl, PMF.map_comp]; rfl
    · rw [keeps_inr, PMF.map_comp]; rfl
  have := lawWith_abs (h' := (Core.beside E (.random ν)).answer) Prod.swap e p (fun _ => none, s)
  refine (congrArg _ this.symm).trans ?_
  rw [aside, lawWith_map, lawWith_serve]; simp only [PMF.map_comp]; exact PMF.map_comp ..
theorem aside_unif {Q A B α σ : Type} {R : Q → Type} [Finite A] [Fintype B] [Nonempty B] [Fintype (A → B)]
    (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog _ (Two R fun _ : A => B) α) (φ : α × σ → ℝ≥0∞) (s : σ) :
    mean (lawWith h (aside (fun _ => unif B) p) s) φ = mean (unif (A → B)) fun H => mean (lawWith (beside h H) p s) φ :=
  aside_whole h _ _ id (fun z F => mean_update z F) p φ s
theorem lawWith_draws {Q α β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Prog Q R β} {d : PMF α}
    {g : α → β} (e : ∀ s, lawWith h f s = d.map fun a => (g a, s)) (s : σ) :
    lawWith h (each n fun _ => f) s = (each n fun _ => d).map fun v => (fun i => g (v i), s) := by
  induction n with
  | zero =>
    exact (congrArg (fun x => PMF.pure (x, s)) (Subsingleton.elim _ _)).trans
      (PMF.pure_map (fun v : Fin 0 → α => (fun i => g (v i), s)) Fin.elim0).symm
  | succ n ih =>
    have : (each (n + 1) fun _ => d) = d.bind fun a => (each n fun _ => d).bind fun v => PMF.pure (Fin.cons a v) := rfl
    rw [this, each_succ, lawWith_seq, e, PMF.bind_map, PMF.map_bind]; congr 1; funext a
    simp only [comp, lawWith_seq, ih, PMF.bind_map, PMF.map_bind, PMF.pure_map, lawWith_pure]; congr 1; funext v
    exact congrArg (fun x => PMF.pure (x, s)) (funext fun i => Fin.cases rfl (fun _ => rfl) i)
section
variable {G E : Type} {RG : G → Type} {RE : E → Type} (g : (z : G) → RG z) (f : (e : E) → RE e)
theorem join_left (z v) : join (update g z v) f = @update _ _ (fun _ _ => propDecidable _) (join g f) (.inl z) v := by
  funext c; rcases c with c | c
  · by_cases h : c = z
    · subst h; simp [join]
    · simp [join, h]
  · simp [join]
theorem join_right (z v) : join g (update f z v) = @update _ _ (fun _ _ => propDecidable _) (join g f) (.inr z) v := by
  funext c; rcases c with c | c
  · simp [join]
  · by_cases h : c = z
    · subst h; simp [join]
    · simp [join, h]
end
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ}
  [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
omit [Fintype K] [Nonempty K] [Nonempty V] in
theorem hashes_pr (p : Prog _ (S.Hashes Y) Prop) : (S.hashes Y).Pr p = (mean W.μ fun ω => mean (unif (X × V → Y)) fun H =>
    mean (lawWith (beside (both (W.g ω) S.ν) H) p fun _ => none) fun r => ind r.1).toReal := by
  rw [hashes, Env.Pr, beside_law, ← Env.Pr, env, rom_pr]; simp only [aside_unif]
omit [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
/-- The members of the shared game answer as those of Theorem 1 do through the relay. -/
theorem Listed.bare_step (ω : W.Ω) (H : X × V → Y) (k : Fin U → K) (c : L.Call Y U) (T : Tab S.RZ) :
    (lawWith (beside (fun c T => lawWith (both (W.g ω) S.ν) (S.member k (S.keys ω k) c) T) H) (L.relay (S.keys ω k) c) T).map
      (fun r => (r.1, (S.keys ω k, k), r.2)) =
    under (beside (both (W.g ω) S.ν) H) ((L.vrf Y).system U false).bare.host c ((S.keys ω k, k), T) := by
  have up' {β : Type} (c : Calc W β) (T) : lawWith (both (W.g ω) S.ν) (up c.prog) T = .pure (c.val ω, T) :=
    (both_up ..).trans (by rw [Calc.runs, PMF.pure_map])
  have base' {β : Type} (c : Calc W β) (T) : lawWith (fun c T => lawWith (both (W.g ω) S.ν) (S.member k (S.keys ω k) c) T)
      (S.base (up c.prog)) T = .pure (c.val ω, T) := by
    rw [base, up, via_via]
    exact lawWith_calc (h := fun c T => lawWith (both (W.g ω) S.ν) (S.member k (S.keys ω k) c) T)
      (fun z u => by simp only [via_call, lawWith_call, member, both]) c T
  simp only [Core.System.bare]
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · simp only [relay, beside_up, lawWith_call, member, under, lawWith_map, PMF.map_comp, beside]; rfl
  · simp only [relay, beside_up, lawWith_call, member, under, lawWith_map, PMF.map_comp, beside]; rfl
  · simp only [relay, lawWith_call, under, lawWith_map, PMF.map_comp, beside]; rfl
  · simp only [relay, lawWith_seq, beside_up, lawWith_call, member, under, lawWith_map, up', PMF.pure_bind, out, beside,
      PMF.pure_map]
  · simp only [relay, under]
    split <;> rename_i h
    · rcases e : L.ring l with _ | g
      · simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]
      · have o : (S.T.opens ((S.T.root g).val ω) ((L.path l ((S.F (k i) none).val ω)).val ω) (S.keys ω k i)).val ω :=
          L.finds ω l g _ e h
        have k' : S.keys ω k i = (S.F (k i) none).val ω := rfl
        simp only [Option.elim, lawWith_map, beside_up, lawWith_seq, base', up', PMF.pure_bind, lawWith_call,
          PMF.map_comp, lawWith_pure]
        simp only [member, lawWith_seq, up', PMF.pure_bind, k'] at o ⊢
        simp only [if_pos o, lawWith_map, lawWith_seq, up', PMF.pure_bind, PMF.bind_map, PMF.map_bind, comp, PMF.pure_map]
        rfl
    · simp only [lawWith_map, lawWith_pure, PMF.pure_map]
  · simp only [relay, under, lawWith_map, lawWith_pure, PMF.pure_map]; rfl
omit [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
theorem Listed.start_law (ω : W.Ω) (H : X × V → Y) (T : Tab S.RZ) :
    lawWith (beside (both (W.g ω) S.ν) H) ((L.vrf Y).system U false).start T = (unif (Fin U → K)).map fun k => ((S.keys ω k, k), T) := by
  have up' {β : Type} (c : Calc W β) (T) : lawWith (both (W.g ω) S.ν) (up c.prog) T = .pure (c.val ω, T) :=
    (both_up ..).trans (by rw [Calc.runs, PMF.pure_map])
  have key (T) : lawWith (beside (both (W.g ω) S.ν) H) (L.vrf Y).keygen T = (unif K).map fun k => (((S.F k none).val ω, k), T) := by
    simp only [lawWith_sample_seq, lawWith_map, beside_up, up', PMF.pure_map]; rfl
  simp only [lawWith_map, lawWith_draws key, PMF.map_comp, ← unif_pi]; rfl
omit [Nonempty V] in
theorem Listed.real_eq (A : ((L.vrf Y).system U false).Player Prop) :
    ((L.vrf Y).system U false).real (S.hashes Y) A = S.real (L.toValues A) := by
  rw [Scheme.real_eq, Core.System.real, hashes_pr, across]; congr 2; funext ω
  simp only [toValues, aside_unif]
  rw [mean_comm]; congr 1; funext H
  rw [Quantum.Code.run, mean_lawWith_seq]
  erw [mean_lawWith_map, L.start_law, mean_map]
  congr 1; funext k
  erw [mean_lawWith_seq, mean_lawWith_serve, lawWith_via]
  refine (congrArg (mean · _) (lawWith_abs (fun T => ((S.keys ω k, k), T)) (L.bare_step ω H k) _ fun _ => none).symm).trans
    ((mean_map ..).trans (congrArg _ (funext fun r => mean_pure ..)))
/-- The first state. -/
def mid₀ (S : Scheme W K X M V) (U : ℕ) : S.Mid U := ([], [], first₀ S.Γ)
variable (A : ((L.vrf Y).system U false).Player Prop)
/-- The chance that the attacker accepts beside the common host. -/
def Listed.yes (ω : W.Ω) (pk : Fin U → V) (val : Fin U × X → V) (y : Fin U × X → Y) (hash : List (Fin U × X) → X × V → Y) : ℝ≥0∞ :=
  mean (lawWith (L.model ω pk val y hash) (A pk) (S.mid₀ U)) fun r => ind r.1
theorem Listed.ideal_eq : S.ideal (L.toValues A) = (mean W.μ fun ω => mean (unif (Fin U → V)) fun pk =>
    mean (unif (Fin U × X → V)) fun f => mean (unif (X × V → Y)) fun H => L.yes A ω pk f (fun e => H (e.2, f e)) fun _ => H).toReal := by
  rw [S.ideal_eq _ false, Scheme.blind]; congr 2; funext ω
  rw [← mean_unif_pick (ι := Fin U) (ι' := Fin U × X) (s := fun e : Fin U × Option X => e.2.elim (.inl e.1) fun x => .inr (e.1, x))
    (by rintro ⟨i, _ | x⟩ ⟨j, _ | x'⟩ <;> simp)]
  congr 1; funext pk; congr 1; funext f
  simp only [toValues, aside_unif]; congr 1; funext H
  rw [lawWith_via]
  exact (congrArg (mean · _) (lawWith_abs (fun s : S.Mid U => s.2.2) (L.relay_model ω pk _ H) (A pk) (S.mid₀ U)).symm).trans (mean_map ..)
theorem Listed.game_eq : (S.hashes Y).Pr (((L.blind Y U).game (unif Y)).run A ()) = (mean W.μ fun ω => mean (unif (Fin U → V)) fun pk =>
    mean (unif (Fin U × X → Y)) fun y => mean (unif (X × V → Y)) fun b => mean (unif (X × Y → V)) fun t =>
      L.yes A ω pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b)).toReal := by
  rw [hashes_pr]; congr 2; funext ω
  have e (b : X × V → Y) : mean (lawWith (beside (both (W.g ω) S.ν) b) (((L.blind Y U).game (unif Y)).run A ()) fun _ => none)
      (fun r => ind r.1) = mean (unif (Fin U × X → Y)) fun y => mean (unif (X × Y → V)) fun t => mean (unif (Fin U → V)) fun pk =>
        L.yes A ω pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b) := by
    rw [← mean_unif_prod (g := fun a : (Fin U × X → Y) × (X × Y → V) => mean (unif (Fin U → V)) fun pk =>
      L.yes A ω pk (fun e => a.2 (e.2, a.1 e)) a.1 (written (fun e => a.2 (e.2, a.1 e)) a.1 b))]
    refine (aside_whole (V := Two (L.blind Y U).V fun _ : Fin U × X => Y) _ _ (unif ((Fin U × X → Y) × (X × Y → V)))
      (fun a => join a.2 a.1) ?_ _ _ _).trans ?_
    · rintro (z | z) F
      · simp only [mean_unif_prod]
        refine Eq.trans ?_ (mean_comm (unif V) ..).symm; congr 1; funext y
        refine (mean_update (B := V) (ι := X × Y) z _).trans ?_; congr 1; funext v; congr 1; funext t
        exact congrArg F (join_left ..)
      · simp only [mean_unif_prod]
        refine (mean_update (B := Y) z _).trans ?_; congr 1; funext v; congr 1; funext y; congr 1; funext t
        exact congrArg F (join_right ..)
    congr 1; funext a
    erw [mean_lawWith_seq, game_first (L.blind Y U) (unif Y) (beside (both (W.g ω) S.ν) b) a.2 a.1, mean_map]
    erw [mean_lawWith_map, mean_lawWith_sample]
    congr 1; funext pk
    erw [mean_lawWith_seq, mean_lawWith_serve,
      ← lawWith_abs (L.seen pk a.1 a.2) (L.blind_model ω pk a.1 b a.2) (A pk) (S.mid₀ U), mean_map]
    exact congrArg _ (funext fun r => mean_pure ..)
  simp only [e]
  rw [mean_comm (unif (Fin U → V))]
  conv_rhs => enter [2, y]; rw [mean_comm (unif (Fin U → V))]; enter [2, b]; rw [mean_comm (unif (Fin U → V))]
  exact mean_comm ..
end Scheme
end Vrf.Ring
