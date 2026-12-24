import Vrf.Transparency.Quantum.Statement.Audit
import Vrf.Transparency.Proof.Histories.Agreement
import Vrf.Vole.Quantum.Proof.Pinned
import Vrf.Select.Main
import Vrf.Core.Main
/-! # The audit without extraction -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Vrf.Vole
open scoped ENNReal
section General
variable {G S W Z P K α β Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K}
theorem outputLifts : OutputLifts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => ⟨c.map _, c.map _, c.map _⟩
theorem witnessed {l : List (S × P)} (h : ∀ x ∈ l, ∃ w, rel x.1 w) :
    ∃ w : List {x : S × W // rel x.1 x.2}, w.map (·.1.1) = l.map (·.1) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨w, e⟩ := ih fun x m => h x (.tail _ m)
    obtain ⟨v, r⟩ := h a (.head _)
    exact ⟨⟨(a.1, v), r⟩ :: w, by simp [e]⟩
theorem fixed_own (g : (c : G ⊕ Z) → Two RG V c) {p : Prog Z V β} (h : NoDraw p) :
    fixed g (own p : World RG V β) = .pure (val (fun z => g (.inr z)) p) :=
  (Math.fixed_via g _ (fun z => g (.inr z)) (fun _ => rfl) p).trans (fixed_eq_val _ h)
/-- The server `B`, a further step `f` with no draw, and the verifier. -/
theorem wins_le {E : Env (G ⊕ Z) (Two RG V)} (st : Math.Steady E) (nd : ∀ s π, NoDraw (Γ.verify s π)) (d₀ : S × P) (B : World RG V α)
    {f : α → World RG V β} (nf : ∀ a, NoDraw (f a)) (l : α → List (S × P)) {l' : β → List (S × P)} (back : β → α)
    (hb : ∀ a, Leaves (fun b => back b = a ∧ l' b = l a) (f a)) {win Bad : β → Prop} {A A' : α → Prop}
    (h : ∀ b (w : List {x : S × W // rel x.1 x.2}), w.map (·.1.1) = (l' b).map (·.1) → win b → A (back b) ∨ A' (back b) ∨ Bad b) :
    wins Γ E (B >>= f) l' win ≤ Γ.sound E (liar rel d₀ l B) + E.Pr (A <$> B) + E.Pr (A' <$> B) + E.Pr (Bad <$> (B >>= f)) := by
  have := st.five (p₁ := do let b ← (B >>= f); let ok ← Γ.verdicts (l' b); pure ((∀ v ∈ ok, v = true) ∧ win b))
    (p₂ := do let x ← liar rel d₀ l B; let ok ← own (Γ.verify x.1 x.2); pure (ok = true ∧ ¬ ∃ w, rel x.1 w))
    (p₃ := A <$> B) (p₄ := A' <$> B) (p₅ := Bad <$> (B >>= f)) (a₁ := 1) (a₂ := -1) (a₃ := -1) (a₄ := -1) (a₅ := -1) (c := 0) fun g => by
      have key : mean (fixed g (do let b ← (B >>= f); let ok ← Γ.verdicts (l' b); pure ((∀ v ∈ ok, v = true) ∧ win b))) ind ≤
          mean (fixed g (do let x ← liar rel d₀ l B; let ok ← own (Γ.verify x.1 x.2); pure (ok = true ∧ ¬ ∃ w, rel x.1 w))) ind +
          mean (fixed g (A <$> B)) ind + mean (fixed g (A' <$> B)) ind + mean (fixed g (Bad <$> (B >>= f))) ind := by
        have vs (l : List (S × P)) : fixed g (Γ.verdicts l : World RG V _) =
            .pure (l.map fun x => val (fun z => g (.inr z)) (Γ.verify x.1 x.2)) :=
          Math.fixed_mapM g _ _ l fun x _ => fixed_own g (nd ..)
        simp only [liar, Math.fixed_seq, Math.fixed_map, mean_bind, mean_map, vs, fixed_own g (nd _ _), fixed_eq_val g (nf _), mean_pure,
          Math.fixed_pure, ← mean_add]
        refine mean_mono _ fun a _ => ?_
        obtain ⟨e1, e2⟩ := Math.fixed_leaves g (hb a) (val g (f a)) (by rw [fixed_eq_val g (nf _)]; simp)
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (add_le_add ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl)) le_rfl))
        rintro ⟨ok, wn⟩
        rw [e2] at ok
        rcases hf : (l a).find? fun x => ¬ ∃ w, rel x.1 w with _ | x
        · obtain ⟨w, e⟩ := witnessed (rel := rel) (l := l a) fun x m => by simpa using List.find?_eq_none.1 hf x m
          rcases h _ w (e2 ▸ e) wn with u | u | u
          exacts [.inl (.inl (.inr (e1 ▸ u))), .inl (.inr (e1 ▸ u)), .inr u]
        · rw [hf, Option.getD_some]
          exact .inl (.inl (.inl ⟨ok _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hf)), by simpa using List.find?_some hf⟩))
      have t {p : World RG V Prop} : mean (fixed g p) ind ≠ ⊤ := mean_ne_top _ fun _ => ind_le_one _
      have := ENNReal.toReal_mono (by simp only [ne_eq, ENNReal.add_eq_top, t, or_self, not_false_eq_true]) key
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t, t⟩, t⟩) t, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t, t⟩) t,
        ENNReal.toReal_add t t] at this
      simp only [Math.pr_fixed]; linarith
  unfold wins System.sound; linarith
theorem pr_collider (E : Env (G ⊕ Z) (Two RG V)) (sus : α → List Br) (holds : Br → Prop) (B : World RG V α) :
    E.Pr ((·.isSome) <$> collider sus holds B) = E.Pr ((fun a => ∃ b ∈ sus a, holds b) <$> B) := by
  simp [collider, Functor.map_map]
theorem wins_plain {E : Env (G ⊕ Z) (Two RG V)} (st : Math.Steady E) (nd : ∀ s π, NoDraw (Γ.verify s π)) (d₀ : S × P) (B : World RG V α)
    (l : α → List (S × P)) {win A A' : α → Prop}
    (h : ∀ b (w : List {x : S × W // rel x.1 x.2}), w.map (·.1.1) = (l b).map (·.1) → win b → A b ∨ A' b) :
    wins Γ E B l win ≤ Γ.sound E (liar rel d₀ l B) + (E.Pr (A <$> B) + E.Pr (A' <$> B)) := by
  have := wins_le st nd d₀ B (f := pure) (fun _ => trivial) l id (fun _ => ⟨rfl, rfl⟩) (win := win) (Bad := fun _ => False) (A := A) (A' := A')
    fun b w e u => (h b w e u).imp_right .inl
  rw [bind_pure, pr_zero E (p := (fun _ => False) <$> B) (Hop.leaves_map _ fun _ => id)] at this
  linarith
theorem beside_whole {E : Env G RG} {E₀ : Env Z V} (h : Whole E) (h₀ : Whole E₀) : Whole (beside E E₀) :=
  ((Core.tables.1 _ _).2.2.2.2 _ _ _ h).1 _ h₀
theorem Sound.liar {E : Env G RG} {E₀ : Env Z V} {ε q d h} (s : Sound Γ E₀ ε) (hE : Whole E) (d₀ : S × P) (l : α → List (S × P))
    {B : World RG V α} (c : Counted Qrom.all Sum.isRight 1 q d h B) : Γ.sound (beside E E₀) (liar rel d₀ l B) ≤ ε q d h := by
  refine s G RG E Qrom.all _ q d h ((Core.tables.1 _ _).2.2.2.1 _ hE _) ?_
  rw [show Sum.elim Qrom.all Qrom.all = (Qrom.all : G ⊕ Z → Bool) from funext fun x => by cases x <;> rfl]
  exact c.map _
end General

open Merkle Agreement in
theorem audit : Audit := by
  intro G₀ G U Y Key Pub Pk D N Z P K R₀ R V L pub T Γ d₀ nd twice run
  have single {pks : List Pk} (ks) (n : ¬ ∃ p ∈ pks.map pub, Double L.opens p) : ∀ b ∈ pairs (Y := Y) (D := D) (N := N) pks ks, ¬ Holds L pub T b := by
    intro b m h
    obtain ⟨⟨p, k, k'⟩, m', rfl⟩ := List.mem_map.1 m
    exact n ⟨_, List.mem_map_of_mem (List.pair_mem_product.1 m').1, k, k', h⟩
  have main (W : Env (G ⊕ Z) (Two R V)) (st : Math.Steady W) :
      (∀ B, Twice.forks L pub T Γ W B ≤ Γ.sound W (liar L.rel d₀ (·.proofs) B) + twice W B) ∧
      ((∀ k p, (L.label k p).Injective) → T.Apart →
        ∀ B, Run.forks L pub T Γ W B ≤ Γ.sound W (liar L.rel d₀ (·.proofs) B) + run W B) := by
    refine ⟨fun B => ?_, fun inj ap B => ?_⟩
    · simp only [twice, doubles, Twice.namer, Twice.collider, pr_collider, Functor.map_map]
      refine wins_plain st nd d₀ B _ fun o w e ⟨a, a', ne⟩ => by_contra fun no => ne ?_
      rw [not_or] at no
      have n2 : ∀ b ∈ suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2), ¬ T.Holds b := fun b m h => no.2 ⟨b, m, h⟩
      rw [← e] at a a'
      have pk : o.a.1 = o.a'.1 := (Point.root.inj ((clean n2).inj _ (.head _) _ (.head _) (a.2.2.2.trans a'.2.2.2.symm))).1
      obtain ⟨k, m, op, l⟩ := a.key
      obtain ⟨k', m', op', l'⟩ := a'.key
      rw [← pk] at op' l'
      obtain rfl := same_key (single (pks := [o.a.1]) _ no.1) (.head _) m m' op op'
      exact (one_root_proof _ _ _ _ T _ _ _ _ _ a.2 a'.2 (l.symm.trans l') n2).2
    · simp only [run, doubles, Run.namer, Run.collider, pr_collider, Functor.map_map]
      refine wins_plain st nd d₀ B _ fun o w e ⟨⟨au, le, a, a'⟩, ne⟩ => by_contra fun no => ne ?_
      rw [not_or] at no
      have nb := single (pks := (List.range (o.e' + 1)).map o.pk) (keys (w.map (·.1.2))) (by rw [List.map_map]; exact no.1)
      have n1 := fun b m h => no.2 ⟨b, List.mem_append_left _ m, h⟩
      have n2 := fun b m h => no.2 ⟨b, List.mem_append_right _ m, h⟩
      rw [← e] at au a a'
      have s v := shows (v := v) au nb ap le a n1
      have s' v := shows (v := v) au nb ap le_rfl a' n2
      have fw v (h : o.a.2.leaf = some v) := (s' v).2 (forward inj au nb le le_rfl ((s v).1 h))
      exact ⟨fw, fun all => Option.ext fun v => ⟨fw v, fun h => (s v).2 (backward inj au nb le le_rfl all ((s' v).1 h))⟩⟩
  refine ⟨main, fun E E₀ ε q d h hE h₀ s => ?_⟩
  have m := main _ (Math.steady_of_whole (beside_whole hE h₀))
  exact ⟨fun B c => (m.1 B).trans (add_le_add (s.liar hE d₀ _ c) le_rfl),
    fun inj ap B c => (m.2 inj ap B).trans (add_le_add (s.liar hE d₀ _ c) le_rfl)⟩
end Vrf.Transparency.Post
