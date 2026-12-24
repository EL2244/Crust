import FoldTower.OracleJoin
import FoldTower.ChainInstances
import FoldTower.StrictVerifierGrinding
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels

lemma Refines.all {St Wit : Type} {π π' : Proto (Outcome St Wit)} (h : Refines π π') {st w} :
    (π'.All fun o => o.st = st ∧ o.extracted = some w) → π.All fun o => o.st = st ∧ o.extracted = some w := by
  induction h with
  | done a b _ => exact fun h => ⟨a.trans h.1, b.trans h.2⟩
  | parse φ _ ih => exact fun h m => ih m (h _)
  | more _ ih => exact fun h m => ih m h
  | coin _ _ ih => exact fun h m => ih m (h _)

theorem Refines.doomed {St Wit : Type} {Rel : St → Wit → Prop} {π π' : Proto (Outcome St Wit)}
    (h : Refines π π') : π'.Doomed Rel → π.Doomed Rel := by
  induction h with
  | done _ _ a => exact fun h e => h (a e)
  | parse φ _ ih => exact fun h m => ih m (h _)
  | more _ ih => exact fun h m => ih m h
  | coin le r ih =>
    rintro (⟨st, w, a, b⟩ | h)
    · exact Or.inl ⟨st, w, a, fun c => (r c).all (b c)⟩
    · exact Or.inr ((Pr_mono fun c hc hd => hc (ih c hd)).trans (h.trans le))

variable {B F Pos Col O O' : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

theorem merged_round {V Γ I : Type} [AddCommGroup V] [Module F V] [Fintype Γ] [Fintype I] {τ h m n : ℕ}
    {lag : Bool} {cf : Γ → I → F} (hM : Merge cf m) (w₀ : Dual F (Tab h V)) (v₀ : F)
    (w : I → Dual F (Tab h V)) (v : I → F) {f : Tab h V} (hf : ¬ (w₀ f = v₀ ∧ ∀ i, w i f = v i)) :
    (Inner.coin (m / Fintype.card F) Γ fun γ => Inner.rounds (τ := τ) lag (2 / Fintype.card F) n h
      (w₀ + ∑ i, cf γ i • w i) (v₀ + ∑ i, cf γ i * v i)).Sound lag f := by
  refine ⟨_, (hM (w₀ f - v₀) (fun i => w i f - v i) ?_).trans (by simp), fun γ hγ =>
    Inner.rounds_sound _ _ _ _ fun e => hγ ?_⟩
  · by_contra hn
    rw [not_or, not_not, not_not] at hn
    exact hf ⟨sub_eq_zero.1 hn.1, fun i => sub_eq_zero.1 (congrFun hn.2 i)⟩
  · simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
    simp only [mul_sub, sum_sub_distrib]; linear_combination e

def Labels (P : ℝ≥0 → Prop) : Iop Pos Col O → Prop
  | .done _ => True
  | .send _ next => ∀ m, Labels P (next m)
  | @Iop.coin _ _ _ ε _ _ next => P ε ∧ ∀ c, Labels P (next c)
  | .commit next => Labels P next
  | .read _ _ next => ∀ c, Labels P (next c)

variable {P : ℝ≥0 → Prop}
lemma labels_bind {ι : Iop Pos Col O} {f : O → Iop Pos Col O'} (hf : ∀ o, Labels P (f o)) :
    Labels P ι → Labels P (ι.bind f) := by
  induction ι with
  | done o => exact fun _ => hf o
  | send _ _ ih => exact fun h m => ih m (h m)
  | coin _ _ _ ih => exact fun h => ⟨h.1, fun c => ih c (h.2 c)⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun h c => ih c (h c)

lemma lift_bind (π : Proto O) (f : O → Proto O') :
    (Iop.lift (π.bind f) : Iop Pos Col O') = (Iop.lift π).bind fun o => .lift (f o) := by
  induction π <;> simp only [Iop.lift, Iop.bind, Proto.bind, *]

lemma ground_of {Str Ans : Type} [Fintype Ans] {g : ℝ≥0 → ℕ} {b : ℕ} {ι : Iop Pos Col O}
    (h : Labels (fun e => e / 2 ^ g e ≤ 1 / 2 ^ b) ι) {fmt : ι.Format Str Ans} (hd : Grinds g ι fmt) :
    ι.Ground (1 / 2 ^ b) fmt := by
  induction ι with
  | done o => trivial
  | send _ _ ih => exact fun m => ih m (h m) (hd m)
  | coin e _ _ ih =>
    refine ⟨⟨1 / 2 ^ g e, ?_, by simpa using hd.1⟩, fun c => ih c (h.2 c) (hd.2 c)⟩
    have := NNReal.coe_le_coe.2 h.1
    push_cast at this ⊢
    rwa [one_div_mul_eq_div]
  | commit _ ih => exact ih h hd
  | read _ _ _ ih => exact fun c => ih c (h c) (hd c)

section
variable {V : Type} [AddCommGroup V] [Module F V] {τ L : ℕ} {e ε : ℝ≥0}
lemma labels_run {h : ℕ} (π : Inner F V τ h) (he : P (e + ε)) : ∀ z v, π.Labels e P →
    Labels P (Iop.lift (π.run ε z v) : Iop Pos Col _) := by
  induction π with
  | done => exact fun _ _ _ => trivial
  | send _ _ ih => exact fun z v h m => ih m z v (h m)
  | coin _ _ _ ih => exact fun z v h => ⟨h.1, fun c => ih c z v (h.2 c)⟩
  | fold _ _ _ ih =>
    refine fun z v h => ⟨h.1 ▸ he, fun y => ?_⟩
    dsimp only
    rw [lift_bind]
    exact labels_bind (fun _ => trivial) (ih y _ _ (h.2 y))

lemma labels_times {h : ℕ} (π : Inner F V τ h) : π.Labels e (fun e' => P (L * e')) →
    (π.times L).Labels (L * e) P := by
  induction π with
  | done => exact id
  | send _ _ ih => exact fun h m => ih m (h m)
  | coin _ _ _ ih => exact fun h => ⟨h.1, fun c => ih c (h.2 c)⟩
  | fold _ _ _ ih => exact fun h => ⟨h.1 ▸ rfl, fun c => ih c (h.2 c)⟩

lemma labels_rounds {lag : Bool} {n : ℕ} : ∀ (h : ℕ) (w : Dual F (Tab h V)) cl,
    (Inner.rounds (τ := τ) lag e n h w cl).Labels e P
  | 0, _, _ => trivial
  | h + 1, _, _ => fun _ _ => ⟨rfl, fun _ => labels_rounds h _ _⟩
end

variable [Inhabited Col]
lemma labels_read (j : ℕ) : ∀ xs : List Pos, Labels P (Iop.readAll (Col := Col) j xs)
  | [] => trivial
  | _ :: xs => fun _ => labels_bind (fun _ => trivial) (labels_read j xs)

theorem strict_rbr (erased : Col → Prop) {good : O × List (Pos → Col) → Prop} (ι : Iop Pos Col O) :
    ∀ Us, (ι.toProto Us).RBR good →
      ((strict erased ι).toProto Us).RBR fun o => ∀ o' ∈ o.1, good (o', o.2) := by
  induction ι with
  | done o => rintro Us h _ ⟨⟩; exact h
  | send _ _ ih => exact fun Us h m => ih m Us (h m)
  | coin _ _ _ ih => exact fun Us ⟨b, h1, h2⟩ => ⟨b, h1, fun c hc => ih c Us (h2 c hc)⟩
  | commit _ ih => exact fun Us h U => ih _ (h U)
  | read j x next ih =>
    intro Us h
    simp only [strict, Iop.toProto]
    split
    · rintro _ ⟨⟩
    · exact ih _ Us h

lemma Row.ground {x : Row} {lv : Level B F} {g : ℝ≥0 → ℕ} {b : ℕ} (h : x.Holds) (m : x.Matches lv)
    (hg : x.Ground g) (hb : b ≤ x.target) : ∀ e ∈ [lv.η, lv.L * (x.roots / Fintype.card F) + lv.ε,
      zetaErr (Fintype.card F) lv.k x.Lp, ptsErr (Fintype.card F) lv.n lv.A lv.t x.Lp x.m,
      2 / Fintype.card F], e / 2 ^ g e ≤ 1 / 2 ^ b := by
  obtain ⟨-, b1, b2, b3, b4, b5, t1, t2, t3, t4⟩ := h
  obtain ⟨m1, m2, -, m4, m5, m6, m7, m8, m9⟩ := m
  have : lv.A = x.A := by rw [Level.A, Row.A, ← m2, m7, m8]; rfl
  rw [Level.η, Level.ε, Level.L, this, m1, m2, m4, m5, m6, m7, m8, m9]
  have key : ∀ {e : ℝ≥0} {k N : ℕ}, Bits e k N → 100 * x.target ≤ N → k ≤ g e → e / 2 ^ g e ≤ 1 / 2 ^ b :=
    fun hB hN hk => le_trans (by gcongr; exact one_le_two) (hB.target (by omega))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨hg.1.elim (fun e => by simp [e]) (key b1 t1), key b2 t2 hg.2.1, key b3 t3 (Nat.zero_le _), key b4 t4 hg.2.2.1,
    key b5 le_rfl hg.2.2.2⟩

theorem Tower.labels {lv : Level B F} {g : ℝ≥0 → ℕ} {b : ℕ} (T : Tower lv) : ∀ x xs, x.Matches lv →
    T.Matches x xs → (∀ y ∈ x :: xs, y.Holds ∧ y.Ground g ∧ b ≤ y.target) → (∀ y ∈ xs, y.roots = 2) →
    ∀ (rs : T.Reads Pos Col) ρ j y p, Labels (fun e => e / 2 ^ g e ≤ 1 / 2 ^ b) (T.iop rs ρ j y p) := by
  induction T with
  | other next => intro x xs _ h; cases xs <;> exact h.elim
  | clear M lag N lay wt =>
    rintro x (_ | _) m h hs - rs ρ j y p r
    swap; · exact h.elim
    have := Row.ground (hs x (by simp)).1 m (hs x (by simp)).2.1 (hs x (by simp)).2.2
    rw [h.2.1, ← h.1] at this
    exact labels_bind (fun _ => trivial) ⟨this _ (by simp), fun c => labels_bind (fun _ =>
      labels_run _ (this _ (by simp)) _ _ (labels_rounds _ _ _)) (labels_read _ _)⟩
  | @step lv lv' M lay wt rest ih =>
    rintro x (_ | ⟨x', xs⟩) m h hs h2 rs ρ j y p
    · exact h.elim
    have a := Row.ground (hs x (by simp)).1 m (hs x (by simp)).2.1 (hs x (by simp)).2.2
    have a' := Row.ground (hs x' (by simp)).1 h.2.2.1 (hs x' (by simp)).2.1 (hs x' (by simp)).2.2
    rw [h.2.1, ← h.1] at a
    rw [h2 x' (by simp), Nat.cast_ofNat] at a'
    refine labels_bind (fun _ => trivial) ⟨a' _ (by simp), fun ξ m => labels_bind (fun o => labels_bind
      (fun _ => trivial) (ih x' xs h.2.2.1 h.2.2.2 (fun y hy => hs y (List.mem_cons_of_mem _ hy))
        (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) _ _ _ _ _)) ?_⟩
    have key : ∀ ζ u, Labels (fun e => e / 2 ^ g e ≤ 1 / 2 ^ b) (ρ.points j y p lv'.L M ζ u fun w cl =>
        (Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1 (wt w) cl
          (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).run lv'.ε
            (fun i => (lv'.z ξ i).1) m.1) := fun ζ u => ⟨a _ (by simp), fun c => labels_bind (fun _ =>
      labels_run _ (a' _ (by simp)) _ _ fun _ => ⟨rfl, fun _ => labels_rounds _ _ _⟩) (labels_read _ _)⟩
    dsimp only
    split
    exacts [⟨a _ (by simp), key⟩, key 0 0]

theorem tower_ground {Pre St Str Ans : Type} [Fintype Ans] {lv : Level B F} {T : Tower lv} {g : ℝ≥0 → ℕ}
    {b : ℕ} {x : Row} {xs : List Row} (m : x.Matches lv) (hT : T.Matches x xs)
    (hs : ∀ y ∈ x :: xs, y.Holds ∧ y.Ground g ∧ b ≤ y.target) (h2 : ∀ y ∈ xs, y.roots = 2)
    {π : Pre → lv.Ξ → (Fin lv.τ → F) × (Fin lv.τ → F) × St → Inner F lv.Row lv.τ (lv.r + 1)}
    (hπ : ∀ u ξ m, (π u ξ m).Labels (x.roots / Fintype.card F)
      fun e => lv.L * e / 2 ^ g (lv.L * e) ≤ 1 / 2 ^ b)
    {ρ : Pre → Read lv Pos Col} {rs : Pre → T.Reads Pos Col} {fmt : (towerIop π ρ rs).Format Str Ans}
    (hd : Grinds g _ fmt) : (towerIop π ρ rs).Ground (1 / 2 ^ b) fmt := by
  have a := Row.ground (hs x (by simp)).1 m (hs x (by simp)).2.1 (hs x (by simp)).2.2
  refine ground_of (fun u => ?_) hd
  exact labels_bind (fun _ => trivial) ⟨a _ (by simp), fun ξ m' => labels_bind
    (fun o => labels_bind (fun _ => trivial) (T.labels x xs m hT hs h2 _ _ _ _ _))
    (labels_run _ (a _ (by simp)) _ _ (labels_times _ (hπ u ξ m')))⟩
end FoldTowerTests
