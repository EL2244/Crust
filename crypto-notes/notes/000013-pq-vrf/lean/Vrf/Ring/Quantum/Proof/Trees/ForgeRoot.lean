import Vrf.Ring.Quantum.Statement.ForgeRoot
import Vrf.Ring.Quantum.Proof.Trees.Ciphered
import Vrf.Ring.Quantum.Proof.Trees.FrameRoot
import Vrf.Ring.Quantum.Proof.SoundTold
import Vrf.Ring.Quantum.Proof.Hide.Top
/-! # Forging under a root -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme Vrf.Ring.Opened
open Vrf.Vole (val fixed_eq_val noDraw_via)
open Quantum (Tabled)
open scoped ENNReal
theorem Rep.le₄ {Q : Type} {R : Q → Type} {x x₁ x₂ x₃ : Env Q R → ℝ} (r : Rep x) (r₁ : Rep x₁) (r₂ : Rep x₂) (r₃ : Rep x₃) {c : ℝ}
    (h : ∀ g, x (.fixed g) ≤ x₁ (.fixed g) + x₂ (.fixed g) + x₃ (.fixed g) + c) {E} (hE : Tabled E all) : x E ≤ x₁ E + x₂ E + x₃ E + c := by
  obtain ⟨p, e⟩ := r; obtain ⟨p₁, e₁⟩ := r₁; obtain ⟨p₂, e₂⟩ := r₂; obtain ⟨p₃, e₃⟩ := r₃
  have := (Math.steady_of_tabled hE).five (p₁ := p) (p₂ := p₁) (p₃ := p₂) (p₄ := p₃) (p₅ := p) (a₁ := 1) (a₂ := -1) (a₃ := -1) (a₄ := -1)
    (a₅ := 0) (c := c) fun g => by have := h g; rw [e, e₁, e₂, e₃] at this; linarith
  rw [e, e₁, e₂, e₃]; linarith
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) [Fintype K] [Nonempty K]
  (T : S.Told) (O : S.Opener) (g : (z : S.Z) → S.RZ z) {a i : ℕ}
/-- The chance that the extractor misses, from the end of a run. -/
def miss (ω : W.Ω) (t : Made T U) (s : S.St) (π : S.Pf) : ℝ≥0∞ := mean (verdict T g ω t s π) fun ok =>
  ind (ok = true ∧ s ∉ (t.2.map (·.2.1)).reverse ∧
    ¬ ∃ w ∈ val (fun c => val g (O.expand c)) (O.extract (s, (S.inst s).val ω) π), S.rel (s, (S.inst s).val ω) w)
variable [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
theorem missed_eq (hT : T.Lifts) (op : O.Plain a i) (c) (A : L.Player Y U _) : T.missed O (outerHash X V Y) (.fixed g) (L.forger c id A) =
    across W fun ω H => mean (unif (Fin U × Option X → V)) fun f => mean (story L T g ω f H (A fun i => f (i, none))) fun r =>
      (L.sub r.1).elim (miss T O g ω r.2.2.2.2 c.1 c.2) fun u => miss T O g ω r.2.2.2.2 (stm ω u) u.π := by
  rw [Told.missed, wide_pr]; congr 1; funext ω H
  rw [Math.fixed_seq, mean_bind, fixed_serve, Listed.forger, plays_eq, mean_lawWith_seq, mean_lawWith_seq]
  refine (mean_lawWith_sample ..).trans (congrArg _ (funext fun f => ?_))
  refine ((liar_ideal g L T ω H hT f).law A (T.start, []) _).trans ((story_abs ..).trans (congrArg _ (funext fun r => ?_)))
  have fin (s π) : mean (fixed (Math.join (Math.join (W.g ω) H) g) do
      let x ← S.full (RG := Outs X V Y) s
      let ok ← own ((S.Γ.verify x π).via (T.ask (fun _ => none) r.2.2.2.2.1))
      let w ← own ((O.extract x π).via O.expand)
      pure (ok = true ∧ s ∉ (r.2.2.2.2.2.map (·.2.1)).reverse ∧ ¬ ∃ w' ∈ w, S.rel x w')) ind = miss T O g ω r.2.2.2.2 s π := by
    simp only [Math.fixed_seq, fixed_full, PMF.pure_bind, fixed_own, mean_bind, Math.fixed_pure, mean_pure,
      fixed_eq_val g (noDraw_via (expand_plain O op) (op.extract ..)), Vole.val_via]
    rw [fixed_via fun z => Hop.fixed_eval g (ask_noDraw T hT _ _ z)]; rfl
  dsimp only [id]
  cases L.sub r.1 with
  | none => exact (mean_pure ..).trans (fin ..)
  | some u =>
    simp only [Option.elim, mean_lawWith_map]
    erw [calc_at ω fun z => ((liar_ideal g L T ω H hT f).oracle r.2.2.2.2 (.inl (.inl z))), mean_pure]
    exact fin ..
omit [Fintype Y] [Nonempty Y] in
theorem ideal_law (hT : T.Lifts) (ω H) (A : L.Player Y U α) (φ) : mean (fixed (tab ω g H) (L.ideal T A)) φ =
    mean (unif (Fin U × Option X → V)) fun f => mean (lawWith (plain L (idealP g T ω) ω f H) (A fun i => f (i, none)) ([], [], T.start, [])) fun r => φ r.1 := by
  rw [Listed.ideal, Math.fixed_via _ _ (Math.join (Math.join (W.g ω) H) g) fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl,
    Math.fixed_map, mean_map, fixed_serve, plays_eq, mean_lawWith_seq]
  exact (mean_lawWith_sample ..).trans (congrArg _ (funext fun f => (liar_ideal g L T ω H hT f).law A (T.start, []) _))
omit [Fintype K] [Nonempty K] [Nonempty V] in
theorem side_pr (p : W.Ω → Prog _ (S.Hashes Y) Prop) : chanceBy W (Scheme.side (.fixed g)) (fun ω => (p ω).via toSide) =
    across W fun ω H => mean (fixed (tab ω g H) (p ω)) ind := by
  refine (by_pr g _).trans ?_; congr 1; funext ω H
  rw [Math.fixed_via _ _ (tab ω g H) fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl]
theorem forge_root (hT : T.Lifts) (pl : S.Plain) (op : O.Plain a i) (c) (A : L.Player Y U _) {E₀} (hE : Tabled E₀ all) :
    tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.teller T (L.forging A)) ≤ T.missed O (outerHash X V Y) E₀ (L.forger c id A) +
      qstray S.T (O.side E₀) (L.strayer O (L.forged T A)) + L.twinsBy (Scheme.side E₀) ((L.ideal T (L.provedOn A)).via toSide) +
      U * Fintype.card K / Fintype.card V := by
  rw [qstray, chance_back, Listed.twinsBy]
  simp only [Listed.strayer, Functor.map_map, extracted_back, ← via_map]
  refine (rep_by _ _).le₄ (rep_wide _ _) (rep_by _ _) (rep_by _ _) (fun g => ?_) hE
  refine (tellIdeal_eq g L T _ hT).trans_le (le_trans ?_ (add_le_add (add_le_add (add_le_add (missed_eq L T O g hT op c A).ge
    (side_pr g _).ge) (side_pr g _).ge) le_rfl))
  have fin {φ : W.Ω → (X × V → Y) → ℝ≥0∞} (one : ∀ ω H, φ ω H ≤ 1) : (mean W.μ fun ω => mean (unif (X × V → Y)) (φ ω)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ (one _)
  simp only [across]
  have f1 := fin (φ := fun ω H => mean (unif (Fin U × Option X → V)) fun f => mean (story L T g ω f H (A fun i => f (i, none))) fun r =>
    (L.sub r.1).elim (miss T O g ω r.2.2.2.2 c.1 c.2) fun u => miss T O g ω r.2.2.2.2 (stm ω u) u.π)
    fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun r => by cases L.sub r.1 <;> exact mean_ind_le_one ..
  have f2 (p : W.Ω → Prog _ (S.Hashes Y) Prop) := fin (φ := fun ω H => mean (fixed (tab ω g H) (p ω)) ind) fun _ _ => mean_le_one _ ind_le_one
  rw [← ENNReal.toReal_add f1 (f2 _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f2 _⟩) (f2 _)]
  refine toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f2 _⟩, f2 _⟩) (by positivity) ?_
  rw [← mean_add, ← mean_add, ← mean_add_const]
  refine mean_mono _ fun ω _ => ?_
  rw [← mean_add, ← mean_add, ← mean_add_const]
  refine mean_mono _ fun H _ => ?_
  refine le_trans ?_ (add_le_add le_rfl (rare_key (S := S) ω))
  simp only [Listed.forged, Math.fixed_seq, Math.fixed_map, mean_bind, mean_map, ideal_law L T g hT, fixed_eq_val _ (getting_plain pl op _),
    mean_pure, Listed.provedOn, mean_lawWith_map, mean_lawWith_serve]
  simp only [story_abs L T g ω _ H (A _)]
  rw [← mean_add, ← mean_add, ← mean_add]
  refine mean_mono _ fun f _ => ?_
  rw [yes, Listed.forging, mean_lawWith_seq, mean_lawWith_serve]
  erw [← mean_add, ← mean_add, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  simp only [law_up, Core.Ring.forges, Math.fixed_seq, mean_map, mean_bind, Math.fixed_pure, mean_pure]
  erw [check_law]
  rcases e : L.sub r.1 with _ | u
  · simp [ind]
  obtain ⟨e₁, e₂, e₃⟩ := sub_eq L e
  simp only [Option.elim, mean_map, miss, ← mean_add_const, List.filterMap_cons, e, List.filterMap_nil]
  refine mean_mono _ fun ok _ => le_trans (ind_mono fun ⟨a, b, new⟩ => ?_)
    ((ind_or_le ..).trans (add_le_add ((ind_or_le ..).trans (add_le_add (ind_or_le ..) le_rfl)) le_rfl))
  have hG : Owned.Holds ω (tab ω g H) := rfl
  by_cases w : ∃ w ∈ wit O ω (tab ω g H) u, S.rel (Owned.stmt ω u) w
  · obtain ⟨w, ew, hw⟩ := w
    by_cases inn : (S.F (S.key w) none).val ω ∈ S.T.keys u.ring
    · obtain ⟨i, hi⟩ := (b _ ((L.keys _ _ e₁ _).1 inn)).1
      exact .inr ⟨i, _, hi.symm⟩
    · exact .inl (.inl (.inr (str_of hG ((getting_val hG _ _).2 ⟨u, List.mem_cons_self, w, ew, hw, rfl⟩) inn)))
  by_cases m : stm ω u ∈ (r.2.2.2.2.2.map (·.2.1)).reverse
  swap; · exact .inl (.inl (.inl ⟨by by_contra n; simp [n] at a, m, w⟩))
  obtain ⟨y, hy, s⟩ := List.mem_map.1 (List.mem_reverse.1 m)
  obtain ⟨l, g', h1, h2, h3, -⟩ := story_served L T g ω f H _ r hr y hy
  rw [s] at h1 h3
  by_cases one : l = r.1.1
  swap; · exact .inl (.inr ⟨l, List.mem_filterMap.2 ⟨_, h1, rfl⟩, one, _, e₁, _, h2, h3⟩)
  subst one
  exact (new y.1 () (by rw [← e₂, ← e₃]; exact h1)).elim
theorem ideal_counted (hT : T.Lifts) {A : L.Player Y U α} {q d h n k} (hk : ∀ x u, Law.Calls all (T.simulate x u) k)
    (pl : Played Sum.isLeft onHash 1 q d h A) (hA : ∀ pk, Law.Calls L.onAct (A pk) n) : Counted all onProof 1 q d (h + n * k) (L.ideal T A) := by
  have : ∀ z, Nonempty (S.RZ z) := fun z => ⟨(S.ν z).support_nonempty.some⟩
  have := ((T.bare_counted hT hk (outerHash X V Y) (wants_fits L (B := S.lying U Y) (fun _ => rfl) (fun _ => Hop.calls_sample _) (fun _ _ _ _ => trivial)
    (fun _ _ _ e' _ _ _ _ => Law.calls_map.2 (Hop.calls_call _ (e' ..))) pl hA)).map Prod.fst).via (f := ofWide) (a' := all) (o' := onProof) (k := 1)
    fun | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩
  rwa [mul_one, one_mul] at this
theorem reads_none {Q β : Type} {R : Q → Type} {p : Prog Q R β} {k} (c : Reads all all p k) : Reads all (fun _ => false) p 0 := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact c.elim
  | ask x p ih => exact ⟨rfl, le_rfl, fun v => ih v (c.2.2 v)⟩
theorem ideal_world (hT : T.Lifts) {A : L.Player Y U α} {q d h n o f i w r t} (C : S.Costs o f i w r) (path : ∀ l v, (L.path l v).prog.Calls o t)
    (pl : Played Sum.isLeft (onBase o) 1 q d h A) (hA : ∀ pk, Law.Calls L.onAct (A pk) n) :
    Counted all (onWorld o) 1 q d (h + n * (r + t + i)) (L.ideal T A) := by
  let m : Nizk.Ask (W.Z ⊕ X × V) S.Z S.St Unit → Bool := fun | .other (.inl z) => o z | _ => false
  let m' : (W.Z ⊕ X × V) ⊕ S.Z → Bool := fun | .inl (.inl z) => o z | _ => false
  have one := Pays.counted (B := S.lying U Y) (a' := fun c => !(c matches .prove ..)) (o' := m) (k := 1) (w := r + t) (v₀ := 0) (v := 0) (e := 0) (c := 0)
    ⟨C.root, path, Hop.calls_sample _, fun _ _ => Hop.calls_call _ le_rfl, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => Hop.calls_call _ le_rfl,
      fun _ _ _ _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)⟩ pl (fun u x => by
        rcases x with (z | z) | a
        exacts [reads_call rfl (by show (o z).toNat ≤ if o z then _ else _; cases o z <;> simp), reads_call rfl (Nat.zero_le _), reads_call rfl (Nat.zero_le _)])
    hA fun x => by split <;> simp [*]
  have two := (wants_fits L (B := S.lying U Y) (fun _ => rfl) (fun _ => Hop.calls_sample _) (fun _ _ _ _ => trivial)
    (fun _ _ _ e' _ _ _ _ => Law.calls_map.2 (Hop.calls_call _ (e' ..))) (played_mark pl (by rintro (((z | z) | a) | c) <;> simp [onBase, onHash])) hA).2
  have ne : ∀ c : Nizk.Ask (W.Z ⊕ X × V) S.Z S.St Unit, Nonempty (c.Reply (Two W.R (Outs X V Y)) S.RZ S.Pf) := fun
    | .other (.inl z) => ⟨W.g W.μ.support_nonempty.some z⟩ | .other (.inr _) => ‹Nonempty Y›
    | .hash z => ⟨(S.ν z).support_nonempty.some⟩ | .prove .. => ⟨none⟩
  have : Nonempty (α × T.τ × List S.St) := ⟨(val (fun _ => Classical.arbitrary _) (L.plays (S.lying U Y) A), T.start, [])⟩
  have := playing.2.1 Unit Unit _ _ α _ _ _ _ ⟨_, fun _ => pure ((), T.start, []), T.bare (RG := Outs X V Y), fun a s => pure (a, s)⟩ _ _ all m'
    1 q d _ 1 0 (i * n) 0 ((playing.1 Unit _ _ _ _ _ 1 q d _).2.2.2.1 _ one) (fun
      | .other (.inl z), s, _ => ⟨_, reads_call rfl (by show (o z).toNat ≤ if o z then _ else _; cases o z <;> simp), rfl⟩
      | .other (.inr g), s, _ => ⟨_, reads_call rfl (Nat.zero_le _), rfl⟩
      | .hash z, s, _ => ⟨_, Ring.reads_via (f := fun z => call (R := Two (Two W.R (Outs X V Y)) S.RZ) (.inr z))
          (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (reads_none (T.ask_reads hT s.1 z)), rfl⟩)
    (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, u, _ => Vole.lawCalls_bind (b := 0) (Vole.lawCalls_map _ (Owned.calls_up (o := fun c => m' (.inl c)) (fun _ => rfl)
          (Owned.calls_up (fun _ => rfl) (C.inst s).law))) fun x => Vole.lawCalls_map _ (Owned.calls_own (fun _ => rfl) (Owned.calls_none _))
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) two _) fun _ _ => trivial
  have c : Counted all m' (1 * 1) q d _ ((L.plays (S.lying U Y) A).serve T.bare (T.start, [])) :=
    (((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()).same (.of_eq (bind_pure _).symm)
  have := (c.map Prod.fst).via (f := ofWide) (a' := all) (o' := onWorld o) (k := 1) fun
      | .inl (.inl z) => reads_call rfl (by show (o z).toNat ≤ if o z then _ else _; cases o z <;> simp)
      | .inl (.inr _) | .inr _ => reads_call rfl (Nat.zero_le _)
  exact this.mono le_rfl le_rfl le_rfl (le_of_eq (by ring))
theorem forged_fits (hT : T.Lifts) {A : L.Player Y U (L.vrf Y).Claim} {n} (hn : Sends Sum.isLeft A n) (q d h) : L.Forged T A q d h n := by
  have short (pk) : Lives (·.2.length ≤ n) (L.provedOn A pk) := (noting_lives L (hn pk) []).map fun r e =>
    (List.length_filterMap_le ..).trans ((List.length_filterMap_le ..).trans (by simpa using e))
  refine ⟨Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl, Lives.law (.via (.via (.map (Lives.serve (P := (·.2.length ≤ n))
      (.after (fun u => .after (fun pk => .map ((short pk).serve _ _) fun _ => id) _) _) _ _) fun _ => id) _) _),
    fun k hk pA => ⟨(ideal_counted L T hT hk pA (act_calls L hn)).map _,
      ideal_counted L T hT hk (h := h + 0) (noted_played L (fun _ => rfl) pA fun _ _ => trivial) (noted_calls L (k := 0) (act_calls L hn) fun _ _ => trivial)⟩,
    fun o f i w r t C path pA => ⟨(ideal_world L T hT C path pA (act_calls L hn)).map _, ?_⟩⟩
  have := (ideal_world L T hT (A := L.provedOn A) (h := h + 0) C path (noted_played L (fun _ => rfl) pA fun _ _ => trivial)
    (noted_calls L (k := 0) (act_calls L hn) fun _ _ => trivial)).via (f := toSide) (a' := all) (o' := Sum.elim o fun _ => false) (k := 1) fun
      | .inl (.inl z) => reads_call rfl (by show (o z).toNat ≤ if o z then _ else _; cases o z <;> simp)
      | .inl (.inr _) | .inr _ => reads_call rfl (Nat.zero_le _)
  rwa [mul_one, one_mul] at this
end Vrf.Ring.QHonest
namespace Vrf.Ring.Opened
open Common Classical Vrf.Qrom Vrf.Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Nizk Scheme QHonest Setup
open Quantum (Tabled)
theorem qForgeRoot : QForgeRoot := by
  intro W K X M V Y _ _ _ _ _ _ _ ⟨S, L, O, E₀, a, i, pl, op, tb⟩ T U c A hT
  refine ⟨?_, fun q d h n hn => forged_fits L T hT hn q d h⟩
  have a := (abs_le.1 (two_errors L T (L.forging A) hT tb)).2
  have b := forge_root L T O hT pl op c A tb
  rw [forges_eq]; linarith
end Vrf.Ring.Opened
