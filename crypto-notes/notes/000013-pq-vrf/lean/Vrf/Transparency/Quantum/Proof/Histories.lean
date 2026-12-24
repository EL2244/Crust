import Vrf.Transparency.Quantum.Statement.Histories
import Vrf.Transparency.Quantum.Proof.Lucky
import Vrf.Transparency.Proof.Histories.Game
/-! # Theorem 3 without extraction -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Vrf.Select Vrf.Vole Anchored
open scoped ENNReal
section Middle
variable {G X Z Y α : Type} {RG : G → Type} {V : Z → Type}
/-- The middle family of calls, put first. -/
def front : (c : (G ⊕ X) ⊕ Z) → Prog (X ⊕ G ⊕ Z) (Two (fun _ => Y) (Two RG V)) (Two (Two RG fun _ => Y) V c)
  | .inl (.inl g) => .ask (.inr (.inl g)) .ret
  | .inl (.inr x) => .ask (.inl x) .ret
  | .inr z => .ask (.inr (.inr z)) .ret
theorem law_front (E : Env G RG) (E' : Env X fun _ => Y) (E₀ : Env Z V) (p : World (Two RG fun _ : X => Y) V α) :
    (beside (beside E E') E₀).law p = (beside E' (beside E E₀)).law (p.via front) := by
  have one (s t u) : (lawWith (beside (beside E E') E₀).answer p ((s, t), u)).map Prod.fst =
      (lawWith (beside E' (beside E E₀)).answer (p.via front) (t, s, u)).map Prod.fst := by
    induction p generalizing s t u with
    | ret a => simp only [lawWith, Prog.via, PMF.pure_map]
    | draw p k ih => simp only [lawWith, Prog.via, PMF.map_bind, ih]
    | ask x k ih =>
      rcases x with (x | x) | x <;> simp only [lawWith, Prog.via, front, Prog.bind, Core.beside, PMF.map_bind, PMF.bind_map, PMF.map_comp] <;>
        exact congrArg _ (funext fun r => ih ..)
  simp only [Env.law, Core.beside, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] at one ⊢
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun t => congrArg _ (funext fun s => congrArg _ (funext fun u => one s t u)))
end Middle

variable {X Key S F Sh C Sd A P K Z G N O : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
  {c : Cipher Key F Sh} {H : Hash X S F C Sd}
variable (c H) in
/-- The challenge is bad for a rotation of the allowed size whose public keys have one key each. -/
def Bad (links : ℕ) (x : Closing S F C A) (γ : (Fin 4 → F) × Sd) : Prop := size x ≤ links ∧ ¬ Double c.opens (H.pub x.1) ∧
  ¬ Double c.opens (H.pub x.2.1) ∧ Cancels c H x γ.1
variable [Fintype F] [Fintype Sd] [Nonempty Sd] {links : ℕ} {εs : ℝ}
theorem bad_le (h0 : 0 ≤ εs) (hs : c.Sums links εs) (x : Closing S F C A) :
    mean (unif ((Fin 4 → F) × Sd)) (fun v => ind (Bad c H links x v)) ≤ .ofReal εs := by
  by_cases e : ∃ γ, Bad c H links x γ; swap
  · exact (mean_le _ fun v _ => (ind_neg fun b => e ⟨v, b⟩).le).trans zero_le
  obtain ⟨_, sz, n, n', k, k', o, o', ne, -⟩ := e
  rw [mean_unif_prod]
  refine (mean_mono _ (g' := fun γ => ind (∑ l ∈ oddLinks c H k k' x, c.G γ l = 0)) fun γ _ => mean_le _ fun _ _ =>
    ind_mono fun b => ?_).trans ?_
  · obtain ⟨_, _, _, κ, κ', u, u', r⟩ := b
    obtain rfl : κ = k := by_contra fun d => n ⟨_, _, d, u, o⟩
    obtain rfl : κ' = k' := by_contra fun d => n' ⟨_, _, d, u', o'⟩
    exact r.2
  · rw [mean_ind]
    exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) h0).2 (hs _ ne ((card_oddLinks ..).trans sz))
/-- The challenges of the output. -/
abbrev ask (f : O → Fork X Key S F Sh C A P n) (o : O) : World (Others R S F C A Sd) V (O × (Fin n → (Fin 4 → F) × Sd)) :=
  (o, ·) <$> each n fun i => call (Sum.inl (Sum.inr ((f o).closing i)))
theorem challenged_rare (h0 : 0 ≤ εs) (hs : c.Sums links εs) {E : Env G R} {E₀ : Env Z V} (hE : Whole E) (h₀ : Whole E₀)
    (f : O → Fork X Key S F Sh C A P n) {B : World (Others R S F C A Sd) V O} {q d h : ℕ}
    (cB : Counted Qrom.all (· matches .inl (.inr _)) 1 q d h B) :
    (Core.beside (Core.beside E (.random fun _ => unif _)) E₀).Pr ((fun r => ∃ i, Bad c H links ((f r.1).closing i) (r.2 i)) <$> (B >>= ask f)) ≤
      work q d (h + n + 1) * εs := by
  rcases n with _ | n
  · exact (pr_zero _ (Hop.leaves_map _ fun _ u => u.choose.elim0)).trans_le (mul_nonneg (sq_nonneg _) h0)
  let g (o : O) : Prog (Closing S F C A) (fun _ => (Fin 4 → F) × Sd) (O × (Fin (n + 1) → (Fin 4 → F) × Sd)) :=
    (o, ·) <$> each (n + 1) fun i => call ((f o).closing i)
  have e : (B >>= ask f).via front = B.via front >>= fun o => left (g o) := by
    simp only [via_bind, ask, g, left, Common.via_map, via_each, via_call]; rfl
  have cv : Counted (Sum.elim Qrom.all (Qrom.all : G ⊕ Z → Bool)) Sum.isLeft 1 q d h (B.via front) := by
    simpa using cB.via (f := front) (a' := Sum.elim Qrom.all Qrom.all) (o' := Sum.isLeft) (k := 1) fun
      | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩
  rw [Env.Pr, law_front, Common.via_map, e]
  refine (rare (unif _) ((Core.tables.1 _ _).2.2.2.1 _ (beside_whole hE h₀) _) h0 (bad_le (H := H) h0 hs) (h := h + (n + 1))
    (cv.bind fun o => isLeft_eq ▸ calls_left (Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 1) fun i => Hop.calls_one _) (by simp))))
    (fun r => (f r.1).closing (if u : ∃ i, Bad c H links ((f r.1).closing i) (r.2 i) then u.choose else 0)) fun t y m u => ?_).trans_eq
    (by push_cast; rfl)
  rw [law_then _ t _ (f := g) fun _ => noDraw_map _ (noDraw_each fun _ _ => trivial)] at m
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [dif_pos u]
  have := u.choose_spec
  simpa only [g, val_map, val_each, val_call] using this

omit [Fintype F] [Fintype Sd] [Nonempty Sd] in
theorem agrees {o : Fork X Key S F Sh C A P n} {γ : Fin n → (Fin 4 → F) × Sd} (st : Setting F Sh) (w : Proved c S) (sm : o.Small links)
    (p : o.Passes c H w.shown γ) (n₁ : ¬ ∃ x ∈ bound c H o, Double (gives c) x) (n₂ : ¬ ∃ x ∈ clashes c H o, Clash H x)
    (n₃ : ¬ ∃ i, Bad c H links (o.closing i) (γ i)) : o.Agrees c H := by
  obtain ⟨_, h2⟩ := st
  have key (j) : ¬ Double c.opens (H.pub (o.g j).pk) := fun d =>
    n₁ ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)), d⟩
  have hb : ∀ a ∈ o.a.rebuilt c H o.x (o.g o.j).pk ++ o.a'.rebuilt c H o.x (o.g o.j').pk, Built c H a :=
    List.forall_mem_append.2 ⟨rebuilt_built _ _ _, rebuilt_built _ _ _⟩
  have one {a} (m : a ∈ o.a.rebuilt c H o.x (o.g o.j).pk ++ o.a'.rebuilt c H o.x (o.g o.j').pk) {r}
      (e : c.E r (H.points a.1.1 a.1.2.1 1) = a.1.2.2.t) : a.2 = r := by_contra fun d =>
    n₁ ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem m)), _, _, d, hb a m, e⟩
  have dig {a b} (m : a ∈ seen c H o) (m') (e : H.digest a = H.digest b) : a = b := by_contra fun d =>
    n₂ ⟨(a, b), List.pair_mem_product.2 ⟨m, m'⟩, d, e⟩
  obtain ⟨p, le, _, du, du', acc, acc'⟩ := p
  exact Unbroken.grows ⟨h2, p, fun i k k' a b u => n₃ ⟨i, (size_closing (p.closed i).2.2.count).trans_le (sm _), key _, key _,
      k, k', a.2, b.2, u⟩, fun j k k' a b => by_contra fun d => key j ⟨_, _, d, a.2, b.2⟩, fun a m b m' e => one m (e ▸ hb b m'),
    fun a m k _ s => one m s, fun a m b m' => dig (List.mem_map_of_mem m) (List.mem_append_left _ (List.mem_map_of_mem m')),
    fun a m j b m' => dig (List.mem_map_of_mem m) (List.mem_append_right _
      (List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_map_of_mem m'⟩))⟩
    acc (List.subset_append_left ..) du le du' acc' (List.subset_append_right ..)
omit [Fintype F] [Fintype Sd] [Nonempty Sd] in
theorem rooted_agrees {T : Merkle.Tree (Pk S F) F F N} (ap : T.Apart) {o : Rooted X Key S F Sh C A P N n} {γ : Fin n → (Fin 4 → F) × Sd}
    (st : Setting F Sh) (w : Proved c S) (sm : o.Small links) (p : o.Passes c H T w.shown γ)
    (n₁ : ¬ ∃ x ∈ bound c H o.toFork, Double (gives c) x) (n₂ : ¬ ∃ x ∈ rootedClashes c H T o, Sum.elim (Clash H) T.Holds x)
    (n₃ : ¬ ∃ i, Bad c H links (o.closing i) (γ i)) : o.Agrees c H := by
  obtain ⟨p, rt, le, le', du, du', r, r'⟩ := p
  have nd (j : Fin (n + 1)) : ((o.g j).entries.map (·.1)).Nodup := by
    induction j using Fin.lastCases with
    | last => exact p.last.distinct
    | cast i => exact (p.closed i).2.1.distinct
  simp only [rootedClashes, not_exists, not_and, List.forall_mem_append, List.forall_mem_map, Sum.elim_inl, Sum.elim_inr] at n₂
  rw [rt _ _ du (le.trans le')] at r
  rw [rt _ _ du' le'] at r'
  obtain ⟨e1, a⟩ := rooted_accepts ap (nd _) du.1 r n₂.2.1
  obtain ⟨e2, a'⟩ := rooted_accepts ap (nd _) du'.1 r' n₂.2.2
  unfold Rooted.Agrees; rw [e1, e2]
  exact agrees (o := o.toFork) st w sm ⟨p, le, le', du, du', a, a'⟩ n₁ (fun ⟨x, m, u⟩ => n₂.1 x m u) n₃

theorem theorem3 : Theorem3 := by
  intro X Key S F Sh C Sd A P K Z G N _ _ _ _ _ V R c H T Γ d₀ E E₀ εs n links q d h W sums st nd hE h₀ e0 hs
  have hE' := beside_whole hE ((Core.tables.1 _ _).1 fun _ : Closing S F C A => unif ((Fin 4 → F) × Sd))
  have steady : Math.Steady W := Math.steady_of_whole (beside_whole hE' h₀)
  have nf {O} (f : O → Fork X Key S F Sh C A P n) (o) : NoDraw (ask (R := R) (V := V) (Sd := Sd) f o) :=
    noDraw_map _ (noDraw_each fun _ _ => trivial)
  refine ⟨fun B cB => ?_, fun ap B cB => ?_⟩ <;> intro rest
  · have m : forks c H Γ W B links ≤ Γ.sound W (liar c.rel d₀ (·.proofs) B) + rest := by
      have := challenged_rare (H := H) e0 hs hE h₀ id cB
      refine (wins_le steady nd d₀ B (nf id) (·.proofs) Prod.fst (fun _ => Hop.leaves_map _ fun _ => ⟨rfl, rfl⟩)
        (A := fun o => ∃ x ∈ bound c H o, Double (gives c) x) (A' := fun o => ∃ x ∈ clashes c H o, Clash H x)
        (Bad := fun r => ∃ i, Bad c H links ((id r.1).closing i) (r.2 i)) fun r w e u => by_contra fun no => ?_).trans ?_
      · obtain ⟨sm, p, na⟩ := u
        simp only [not_or] at no
        exact na (agrees st w sm (by rwa [← e] at p) no.1 no.2.1 no.2.2)
      · simp only [rest, sums, doubles, pr_collider, Functor.map_map]; linarith
    exact ⟨m, fun ε q' d' h' s c' => m.trans (add_le_add (s.liar hE' d₀ _ c') le_rfl)⟩
  · have m : Rooted.forks c H T Γ W B links ≤ Γ.sound W (liar c.rel d₀ (·.proofs) B) + rest := by
      have := challenged_rare (H := H) e0 hs hE h₀ Rooted.toFork cB
      refine (wins_le steady nd d₀ B (nf Rooted.toFork) (·.proofs) Prod.fst (fun _ => Hop.leaves_map _ fun _ => ⟨rfl, rfl⟩)
        (A := fun o => ∃ x ∈ bound c H o.toFork, Double (gives c) x) (A' := fun o => ∃ x ∈ rootedClashes c H T o, Sum.elim (Clash H) T.Holds x)
        (Bad := fun r => ∃ i, Bad c H links (r.1.toFork.closing i) (r.2 i)) fun r w e u => by_contra fun no => ?_).trans ?_
      · obtain ⟨sm, p, na⟩ := u
        simp only [not_or] at no
        exact na (rooted_agrees ap st w sm (by rwa [← e] at p) no.1 no.2.1 no.2.2)
      · simp only [rest, sums, doubles, pr_collider, Functor.map_map]; linarith
    exact ⟨m, fun ε q' d' h' s c' => m.trans (add_le_add (s.liar hE' d₀ _ c') le_rfl)⟩
end Vrf.Transparency.Post
