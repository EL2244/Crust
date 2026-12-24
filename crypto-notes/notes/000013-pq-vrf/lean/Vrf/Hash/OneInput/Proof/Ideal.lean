import Vrf.Hash.OneInput.Proof.Rare
import Common.OracleGames.Proof.RelayTop
/-! The ideal game of the simulator as a mean over its draw and the table of outputs. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function
open scoped ENNReal
variable {Msg X α En Y : Type} {s : Shape Msg} {e : s.Pt ↪ X} {n : ℕ}

section
variable [Fintype Y] [Nonempty Y] {RG : X → Type}
abbrev Under (RG : X → Type) (En Y : Type) := Prog (X ⊕ Empty ⊕ En) (Two RG (Two Nothing fun _ => Y))
def join (g : (x : X) → RG x) (T : En → Y) : (z : X ⊕ Empty ⊕ En) → Two RG (Two Nothing fun _ => Y) z
  | .inl x => g x | .inr (.inl _) => () | .inr (.inr a) => T a
def strip (g : (x : X) → RG x) : Under RG En Y α → Prog En (fun _ => Y) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => strip g (k b)
  | .ask (.inl x) k => strip g (k (g x))
  | .ask (.inr (.inl _)) k => strip g (k ())
  | .ask (.inr (.inr a)) k => .ask a fun y => strip g (k y)
omit [Fintype Y] [Nonempty Y] in
theorem fixed_strip (g : (x : X) → RG x) (T : En → Y) (p : Under RG En Y α) : fixed T (strip g p) = fixed (join g T) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => rcases z with x | z | a <;> exact ih _
theorem fixed_down (g : (x : X) → RG x) (ν : (z : Empty ⊕ En) → PMF (Two Nothing (fun _ => Y) z)) (hν : ∀ a, ν (.inr a) = unif Y)
    (p : Under RG En Y α) (T) : fixed g (Prod.fst <$> down ν p T) = lazy (fun _ => unif Y) (strip g p) fun a => T (.inr a) := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
  | ask z k ih =>
    rcases z with x | z | a
    · exact ih _ T
    · exact z.elim
    · cases h : T (.inr a) with
      | some v => rw [down_some ν k h, ih, strip, lazy]; simp only [h]
      | none =>
        rw [down_none ν k h, strip, lazy, hν]; simp only [h]
        refine congrArg (unif Y).bind (funext fun v => (ih v _).trans (congrArg _ (funext fun b => ?_)))
        by_cases c : b = a
        · subst c; simp
        · simp [c]
theorem fixed_aside [Fintype En] [i : Fintype (En → Y)] (g : (x : X) → RG x) (ν : (z : Empty ⊕ En) → PMF (Two Nothing (fun _ => Y) z))
    (hν : ∀ a, ν (.inr a) = unif Y) (p : Under RG En Y α) : fixed g (aside ν p) = (unif (En → Y)).bind fun T => fixed (join g T) p := by
  rw [aside, serve_keeps, fixed_down g ν hν, Subsingleton.elim i (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _)]
  exact ((Quantum.Textbook.randomFunction En Y α _).1).trans (congrArg _ (funext fun T => fixed_strip g T p))
end

variable [Fintype X] [Fintype Msg] (e) (χ : PMF (Fin n → Half)) (corrupt : Bool)
local notation "S" => system s e χ corrupt
local notation "M" => sim s e χ corrupt
abbrev pkOf (salt : Fin n → Half) (ω : Full s X n) : Fin n → Key := ω.1.pk e salt
/-- The chance of out under the programmed oracle (true) or the ideal one. -/
abbrev twinChance (salt : Fin n → Half) (b : Bool) (A : (S).Player α) (out : α → (S).Log → Full s X n → Prop) : ℝ≥0∞ :=
  View.chance (twin e salt χ corrupt b) (pkOf e salt) [] A out
theorem fixed_sim (g : X → Node) (salt) (ω : Full s X n) (x) (L : (S).Log) :
    fixed (join g ω.2) (((M).game fun _ => unif Node).host x ((salt, ω.1, System.acts L), System.acts L)) =
      let r := twin e salt χ corrupt false ω x L; .pure (r.1, (salt, ω.1, System.acts r.2), System.acts r.2) := by
  rcases x with x | a | a | p
  · by_cases h : ∃ a, Opens (System.acts L) a ∧ e (tipOf e salt ω.1 a) = x
    · have o := (opened_iff (χ := χ) (corrupt := corrupt)).2 h.choose_spec.1
      have h' : ∃ a, (S).opens (System.acts L) a ∧ e (ω.1.tip e salt (a.1, a.2.1) a.2.2) = x := h
      simp only [System.Sim.game, sim, System.Sim.under, dif_pos h', twin, host, ideal, pickOr, dif_pos h, Bool.false_eq_true, if_false]
      refine fixed_map_pure _ (a := (ω.2 h.choose, salt, ω.1, System.acts L)) ?_
      show fixed _ (Prog.bind (if System.Opened (System.acts L) h.choose then _ else _) _) = _
      rw [if_pos o]; rfl
    · have h' : ¬ ∃ a, (S).opens (System.acts L) a ∧ e (ω.1.tip e salt (a.1, a.2.1) a.2.2) = x := h
      simp only [System.Sim.game, sim, System.Sim.under, dif_neg h', twin, host, ideal, pickOr, dif_neg h, Bool.false_eq_true, if_false]
      rfl
  · rfl
  · rfl
  · exact p.elim
theorem sim_eq (A : (S).Player Prop) : (rom X).Pr (((M).game fun _ => unif Node).run A ()) =
    (mean χ fun salt => twinChance e χ corrupt salt false A fun a _ _ => a).toReal := by
  rw [pr_rom]
  refine congrArg _ ((mean_congr _ fun g _ => ?_).trans (mean_const ..))
  refine (congrArg (mean · ind) (fixed_aside (En := Entry s n) (Y := Node) g _ (fun _ => rfl) _)).trans ((Common.mean_bind ..).trans ?_)
  have swap (φ : (Fin n → Half) → Full s X n → ℝ≥0∞) : mean χ (fun salt => mean (unif (Full s X n)) (φ salt)) =
      mean (unif (Entry s n → Node)) fun T => mean χ fun salt => mean (unif (Draw s X n)) fun w => φ salt (w, T) := by
    rw [← mean_comm χ]; exact mean_congr χ fun _ _ => (mean_unif_prod _).trans (mean_comm ..)
  refine Eq.trans ?_ (swap _).symm
  refine mean_congr _ fun T _ => (Common.mean_bind ..).trans (mean_congr _ fun salt _ => (Common.mean_bind ..).trans (mean_congr _ fun w _ => ?_))
  show mean (fixed _ (Prog.bind ((A (w.pk e salt)).serve _ ((salt, w, System.acts ([] : (S).Log)), System.acts ([] : (S).Log))) _)) ind =
    val _ _ (A (w.pk e salt)) []
  generalize A (w.pk e salt) = p
  generalize ([] : (S).Log) = L
  induction p generalizing L with
  | ret a => exact mean_pure ..
  | draw p k ih => exact (Common.mean_bind ..).trans (mean_congr _ fun b _ => ih b L)
  | ask x k ih =>
    rw [val_ask, ← ih]
    show mean (fixed _ (Prog.bind (Prog.bind (((M).game fun _ => unif Node).host x _) _) _)) ind = _
    exact congrArg (mean · ind) ((congrArg _ (Law.bind_assoc ..)).trans ((fixed_bind ..).trans
      ((congrArg (PMF.bind · _) (fixed_sim e χ corrupt g salt (w, T) x L)).trans (PMF.pure_bind ..))))
theorem sim_still : (M).Still (fun _ => unif Node) 1 := by
  rintro (x | a | a | p) ⟨⟨salt, w, l⟩, l'⟩ h
  · by_cases h' : ∃ a, (S).opens l a ∧ e (w.tip e salt (a.1, a.2.1) a.2.2) = x
    · simp only [System.Sim.game, sim, System.Sim.under, dif_pos h']
      by_cases o : System.Opened l' h'.choose
      · refine ⟨.ask (.inr (.inr h'.choose)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
        show _ <$> Prog.bind (if System.Opened l' h'.choose then _ else _) _ = _
        rw [if_pos o]; rfl
      · refine ⟨.ret 0, trivial, ?_⟩
        show _ <$> Prog.bind (if System.Opened l' h'.choose then _ else _) _ = _
        rw [if_neg o]; rfl
    · simp only [System.Sim.game, sim, System.Sim.under, dif_neg h']
      exact ⟨.ret _, trivial, rfl⟩
  · cases h
  · cases h
  · exact p.elim

variable {e χ corrupt} {salt : Fin n → Half} (ok : s.Ok) (hs : Injective salt) {q d c N : ℕ} {A : (system s e χ corrupt).Player α}
  (hA : Plays Sum.isLeft q d c A)
include ok hs hA
theorem twin_close (ct : s.counter) (out) : Quantum.Textbook.Close (twinChance e χ corrupt salt true A out).toReal
    (twinChance e χ corrupt salt false A out).toReal (2 * √(d * q * δ s n)) (c * δ s n) :=
  hide hA (twin e salt χ corrupt) _ [] (fun ω L x => ∃ y, x = .inl y ∧ whole e salt ω y ≠ ideal e salt (System.acts L) ω y)
    (fun b ω x l k => by cases x <;> first | rfl | cases k)
    (fun ω x l k => by
      cases x with
      | inl y => exact congrArg (·, l) (by_contra fun f => k ⟨rfl, y, rfl, f⟩)
      | inr c => rfl) (views salt ok) (fun _ _ _ _ h => by cases h) (fun _ _ _ v => funext (view_iff.1 v).1.pk)
    (le_max_of_le_right (by positivity)) (fun L ω₀ x r k => by
      cases x with
      | inl y => exact (rare_hit ω₀ ok ct hs r y).mono (fun _ _ ⟨_, a, b⟩ => by cases a; exact b) le_rfl
      | inr => cases k) out
/-- From the programmed oracle to the real game. -/
theorem twin_le (hN : Sends Sum.isLeft A N) (out : α → (S).Log → Full s X n → Prop) (out' : α → (S).Log → Real X n → Prop)
    (h : ∀ a L ω, Good ω.1 → out a L ω → out' a L (whole e salt ω, ω.1.2.1)) :
    twinChance e χ corrupt salt true A out ≤ realChance e χ corrupt salt A out' +
      .ofReal ((n * 2 ^ s.h) ^ 2 / 2 ^ 256 + work q d (c + N) * miss s) := by
  let Bad (ω : Real X n) (L : (S).Log) := ∃ b ∈ asked e χ corrupt L, Lost e salt ω b
  have lost := lost_bound e χ corrupt salt ok hA hN (k := 0) (fun _ => []) fun _ => le_rfl
  refine (whole_le (e := e) ok hs _ (fun ω => val (realHost e χ corrupt salt ω) (fun a L => ind (out' a L ω) + ind (Bad ω L))
    (A (realPub e salt ω)) []) (fun _ => val_le_one _ (fun _ _ => ind_le_one _) ..) fun ω g => ?_).trans ?_
  · rw [show realPub e salt (whole e salt ω, ω.1.2.1) = pkOf e salt ω from funext (whole_pk ok hs g)]
    refine (val_until (· = ·) (Bad _) ?_ (fun _ _ => ind_le_one _) (fun _ _ => ind_le_one _) ?_ _ [] [] rfl).2 ?_
    · rintro (x | c) l ⟨b, u, v⟩
      · exact ⟨b, u, v⟩
      · exact ⟨b, (List.Sublist.filterMap _ (List.sublist_cons_self ..)).subset u, v⟩
    · rintro (x | c) l _ rfl
      · exact .inr ⟨rfl, rfl⟩
      · by_cases f : ∀ a ∈ named e χ corrupt c, ¬ Lost e salt (whole e salt ω, ω.1.2.1) a
        · have : ansI e χ corrupt salt (whole e salt ω ∘ e) ω.1.2.1 c = ans e χ corrupt ω c := by
            rcases c with a | a | p
            · have u := f a rfl
              refine (whole_eval ok hs g a).trans ?_
              rw [Lost, realPub, whole_pk ok hs g, whole_rand ok hs g (Entry.cell a), whole_pick ok hs g (Entry.cell a)] at u
              obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 u
              rw [hz]; rfl
            · exact whole_act ok hs g χ corrupt a
            · exact p.elim
          exact .inr ⟨this, by simp only [twin, realHost, host, this]⟩
        · push Not at f; obtain ⟨a, u, v⟩ := f
          exact .inl ⟨a, List.mem_filterMap.2 ⟨_, List.mem_cons_self, u⟩, v⟩
    · rintro a l _ rfl; exact (ind_mono (h a l ω g)).trans le_self_add
  · simp only [val_add, mean_add]
    rw [ENNReal.ofReal_add (by positivity) (by exact mul_nonneg (sq_nonneg _) (miss_nonneg s)), add_assoc, add_comm (ENNReal.ofReal _)]
    gcongr
    · exact le_rfl
    · exact lost
end Vrf.Hash.OneInput
