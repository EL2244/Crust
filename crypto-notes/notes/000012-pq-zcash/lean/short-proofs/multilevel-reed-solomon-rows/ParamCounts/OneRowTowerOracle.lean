import ParamCounts.PlainPackedLevels
import PolyMultipliers.LevelsAsOracleProofs
import PolyMultipliers.HonestRuns
/-! Towers of one-row levels as oracle proofs; completeness. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {Pos Col Out B F I W J Ch St St' O Q Cells Ξ Y A Γ T : Type} [Inhabited Col] [Field B] [Field F]
  [Algebra B F] [Fintype I] [Fintype W] [Fintype J] [Fintype Ch] [Fintype Q] [Fintype Ξ] [Fintype A]
  [Fintype Γ] [Fintype T] {Dom : Finset B} {H n : ℕ}

lemma early_runs [Fintype F] (j : ℕ) (pts : Q → List Pos) (ℒ : ℕ) (η εq εm : ℝ≥0) (cf : Γ → A → F)
    (w : (Pos → Col) → Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : (Pos → Col) → Ξ → Y → Q → A → T → Term F n) (v : (Pos → Col) → Ξ → Y → Q → A → F)
    (Us : List (Pos → Col)) : ∃ op : Q → Pos → Col, (∀ q, ∀ x ∈ pts q, op q x = Us[j]?.getD default x) ∧
      (earlyIop j pts ℒ η εq εm cf w tm v).Runs Us (earlyDown ℒ η εq εm cf (fun ξ υ q => w (op q) ξ υ q)
        (fun ξ υ q => tm (op q) ξ υ q) fun ξ υ q => v (op q) ξ υ q) := by
  choose op e h using fun q => iop_readAll j (pts q) Us
  refine ⟨op, h, ?_⟩
  unfold Iop.Runs earlyIop earlyDown
  simp only [Iop.toProto, Proto.bind]
  congr 1; funext ξ; congr 1; funext υ; congr 1; funext c
  rw [iop_bind, e]
  exact iop_lift _ Us

lemma clear_runs [Fintype F] (idx : J → Fin n → Bool) (j : ℕ) (pts : Q → List Pos) (εq εm : ℝ≥0)
    (cf : Γ → A → F) (w : (Pos → Col) → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : (Pos → Col) → Q → A → T → Term F n) (v : (Pos → Col) → Q → A → F) (Us : List (Pos → Col)) :
    ∃ op : Q → Pos → Col, (∀ q, ∀ x ∈ pts q, op q x = Us[j]?.getD default x) ∧
      (clearIop B H idx j pts εq εm cf w tm v).Runs Us (.send (Table B J H) fun f =>
        (handDownDeferred εq εm cf (fun q => w (op q) q) (fun q => tm (op q) q) fun q => v (op q) q).bind
          fun o => .done (f, o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2)) := by
  choose op e h using fun q => iop_readAll j (pts q) Us
  refine ⟨op, h, ?_⟩
  unfold Iop.Runs clearIop handDownDeferred
  simp only [Iop.toProto, Proto.bind]
  congr 1; funext f; congr 1; funext c
  rw [iop_bind, e]
  exact iop_lift _ Us

lemma pass_congr (lv : Level F I W Ch Dom H) (y' : O → W → F) {pos : Dom → Pos} {row : Col → W → B}
    {U U' : Pos → Col} {t : lv.Clear St O} {G : lv.Row} {x : Dom} (e : U (pos x) = U' (pos x)) :
    lv.pass y' (lv.state pos row U t) G x ↔ lv.pass y' (lv.state pos row U' t) G x := by
  simp only [Level.pass, Level.state, e]

variable [FiniteDimensional B F]

omit [FiniteDimensional B F] in
lemma KnowsListed.knows {Wit : Type} {ℒ : ℕ} {ι : Iop Pos Col (Out × Prop)} {Us : List (Pos → Col)}
    {ext : Out → List (Pos → Col) → Wit} {Rel : Out → Wit → Prop} (h : KnowsListed ℒ ι Us ext Rel) :
    Knows ι Us ext Rel :=
  let ⟨_, _, h⟩ := h; Proto.RBR.mono (fun _ a => ⟨a.1, fun b => (a.2 b).2⟩) h

theorem iop_over_list (lv : Level F I W Ch Dom H) (pos : Dom → Pos) {row : Col → W → B}
    (hok : ∀ c, lv.ok (row c)) {ι : St → Iop Pos Col O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B (W × I) H → Prop} {Us : List (Pos → Col)}
    (s : ∀ U st, ∃ π, (ι st).Runs (Us ++ [U]) π ∧
      SoundAll lv.ℒ (Rel st) π (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Cells → lv.Row) {next : lv.Clear St O → Iop Pos Col (Out × Prop)}
    {ext : Out → List (Pos → Col) → Cells} (h : ∀ U t, Knows (next t) (Us ++ [U]) ext fun _ f =>
      lv.Valid y' y'' Adm (lv.state pos row U t) (read f)) :
    KnowsListed lv.ℒ (lv.iop ι next) Us (fun o Vs => lv.solve y'
      (lv.state pos row (Vs[Us.length]?.getD default) o.1) (read (ext o.2 Vs))) fun o => Rel o.1.1 := by
  choose 𝒯 c₁ c₂ using fun U : Pos → Col =>
    level_list (St := St) lv y' (fun i x => row (U (pos x)) i) fun x => hok _
  refine ⟨𝒯, c₁, fun U st => ?_⟩
  obtain ⟨π, r, s⟩ := s U st
  have := c₂ U π y'' Adm _ s st
  refine iop_compose ?_
  rw [r]
  refine (Proto.rbr_bind _ _).2 (this.mono fun o ho hh => ?_)
  obtain ⟨bad, b1, b2⟩ := ho hh
  refine ⟨bad, b1, fun c hc => iop_compose ((h U (st, o, hh, c)).mono fun r ⟨⟨Vs, e⟩, a⟩ =>
    ⟨(List.prefix_append _ _).trans ⟨Vs, e⟩, fun b => ?_⟩)⟩
  have : r.2[Us.length]?.getD default = U := by simp [← e]
  dsimp only
  rw [this]
  exact b2 c hc _ (a b)

theorem iop_over (lv : Level F I W Ch Dom H) (pos : Dom → Pos) {row : Col → W → B}
    (hok : ∀ c, lv.ok (row c)) {ι : St → Iop Pos Col O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B (W × I) H → Prop} {Us : List (Pos → Col)}
    (s : ∀ U st, ∃ π, (ι st).Runs (Us ++ [U]) π ∧
      SoundAll lv.ℒ (Rel st) π (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Cells → lv.Row) {next : lv.Clear St O → Iop Pos Col (Out × Prop)}
    {ext : Out → List (Pos → Col) → Cells} (h : ∀ U t, Knows (next t) (Us ++ [U]) ext fun _ f =>
      lv.Valid y' y'' Adm (lv.state pos row U t) (read f)) :
    Knows (lv.iop ι next) Us (fun o Vs => lv.solve y' (lv.state pos row (Vs[Us.length]?.getD default) o.1)
      (read (ext o.2 Vs))) fun o => Rel o.1.1 :=
  (iop_over_list lv pos hok s read h).knows

theorem iop_over_once (lv : Level F I W Ch Dom H) (hk : lv.μ * H + finrank B F * lv.μ + lv.t ≤ lv.N)
    {pos : Dom → Pos} (hpos : pos.Injective) {row : Col → W → B}
    {ι : St → Iop Pos Col O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Us : List (Pos → Col)} (f : Table B (W × I) H) (hf : lv.Holds row f)
    {next : lv.Clear St O → Iop Pos Col (Out × Prop)}
    (h : ∀ U t G, lv.eqs y'' Adm (lv.state pos row U t) G → (∀ x, lv.pass y' (lv.state pos row U t) G x) →
      ((next t).toProto (Us ++ [U])).Complete fun o => o.1.2) :
    ∃ U, ∀ st, (∃ π, (ι st).Runs (Us ++ [U]) π ∧
      π.Complete fun o => fold (fun j => y' o j.1 * y'' o j.2) (fun j => (f j : B[X])) ∈ Adm o) →
      ((afterCommit (lv.iop ι next)).toProto (Us ++ [U])).Complete fun o => o.1.1.1.1 = st ∧ o.1.2 := by
  choose col hcol using hf
  refine ⟨Function.extend pos col default, fun st ⟨π, r, s⟩ => ⟨st, ?_⟩⟩
  beta_reduce
  rw [iop_bind, r]
  refine (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 (s.mono fun o ho => ?_))
  refine ⟨⟨_, mem_degreeLT.2 (fold_deg (fun j => y' o j.1 * y'' o j.2) fun j => mem_degreeLT.1 (f j).2)⟩,
    fun c => ?_⟩
  obtain ⟨a, b, e⟩ := honest_row ((lv.real c.1.2 (y' o) (y'' o)).late (lv.hz c.2)) f Dom
  beta_reduce
  rw [iop_bind]
  refine (Proto.complete_bind _ _).2 ((h _ (st, o, _, c) ⟨_, mem_degreeLT.2 (deg_lt_mono a (by omega))⟩
    (by exact ⟨⟨c.1.2, ho⟩, b⟩) fun x => ?_).mono fun r hr => ⟨rfl, hr⟩)
  simp only [Level.pass, Level.state, hpos.extend_apply, hcol, ev_sum, ev_mul]

theorem iop_over_complete (lv : Level F I W Ch Dom H) (hk : lv.μ * H + finrank B F * lv.μ + lv.t ≤ lv.N)
    {pos : Dom → Pos} (hpos : pos.Injective) {row : Col → W → B}
    {ι : St → Iop Pos Col O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Us : List (Pos → Col)} (st : St) (f : Table B (W × I) H) (hf : lv.Holds row f)
    (s : ∀ U, ∃ π, (ι st).Runs (Us ++ [U]) π ∧
      π.Complete fun o => fold (fun j => y' o j.1 * y'' o j.2) (fun j => (f j : B[X])) ∈ Adm o)
    {next : lv.Clear St O → Iop Pos Col (Out × Prop)}
    (h : ∀ U t G, lv.eqs y'' Adm (lv.state pos row U t) G → (∀ x, lv.pass y' (lv.state pos row U t) G x) →
      ((next t).toProto (Us ++ [U])).Complete fun o => o.1.2) :
    ((lv.iop ι next).toProto Us).Complete fun o => o.1.1.1.1 = st ∧ o.1.2 :=
  let ⟨U, k⟩ := iop_over_once lv hk hpos (ι := ι) f hf h; ⟨U, k st (s U)⟩

section Two
variable {W' Ch' Q' A' Γ' T' : Type} [Fintype F] [Fintype W'] [Fintype Ch'] [Fintype Q'] [Fintype A']
  [Fintype Γ'] [Fintype T'] {Dom' : Finset B} {H' H'' a b : ℕ}
  (lv : Level F I W Ch Dom H) (lv' : Level F (Fin b → Bool) W' Ch' Dom' H')
  (pos : Dom → Pos) (col : Col → W → B) (pos' : Dom' → Pos) (col' : Col → W' → B)
  {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
  {Rel : St → Table B (W × I) H → Prop} {η εq εm εq' εm' : ℝ≥0}
  {V : Type} [AddCommGroup V] [Module B V] {view : Table B (W' × (Fin b → Bool)) H' → V}
  {read : V → lv.Row} {row : W' → Fin a → Bool} {pin : Ξ → V → Y}
  {pts : Q → List Dom} {cf : Γ → A → F}
  {w : Late St W O F Ch Dom → Ξ → Y → Q → A → (Fin (a + b) → Bool) → Dual F F[X]}
  {tm : Late St W O F Ch Dom → Ξ → Y → Q → A → T → Term F (a + b)}
  {v : Late St W O F Ch Dom → Ξ → Y → Q → A → F}
  {read' : Table B J H'' → lv'.Row} {idx : J → Fin n → Bool} {pts' : Q' → List Dom'} {cf' : Γ' → A' → F}
  {w' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → (Fin n → Bool) → Dual F F[X]}
  {tm' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → T' → Term F n}
  {v' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → F}

theorem two_once
    (e : ∀ p ξ υ q f, (lv.eqs y'' Adm p (read (view f)) ∧ ∀ x ∈ pts q, lv.pass y' p (read (view f)) x) ∧
      pin ξ (view f) = υ →
      Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f)
    (e' : ∀ p q f, (lv'.eqs (colW a) (fun o => {h | o.2.1 h = o.2.2}) p (read' f) ∧
      ∀ x ∈ pts' q, lv'.pass (rowW b row) p (read' f) x) → Meets idx (w' p q) (tm' p q) (v' p q) f)
    (hk : lv.μ * H + finrank B F * lv.μ + lv.t ≤ lv.N) (hk' : lv'.μ * H' + finrank B F * lv'.μ + lv'.t ≤ lv'.N)
    (i₁ : pos.Injective) (i₂ : pos'.Injective) (s₃ : ∀ G, ∃ f, read (view f) = G ∧ lv'.Holds col' f)
    (s₄ : read'.Surjective) (f : Table B (W × I) H) (hf : lv.Holds col f) : ∃ U, ∀ st,
    ((π st).Complete fun o => fold (fun j => y' o j.1 * y'' o j.2) (fun j => (f j : B[X])) ∈ Adm o) →
    ((afterCommit (twoIop lv lv' pos col pos' col' π η εq εm pts cf w tm v H'' idx εq' εm' pts' cf' w' tm'
      v')).toProto [U]).Complete fun o => o.1.1.1.1 = st ∧ o.1.2 := by
  refine (iop_over_once lv hk i₁ (Us := []) (ι := fun st => .lift (π st)) f hf fun U t G g1 g2 => ?_).imp
    fun U k st hπ => k st ⟨_, iop_lift _ _, hπ⟩
  obtain ⟨f', rfl, hf'⟩ := s₃ G
  refine (iop_over_complete lv' hk' i₂ (Us := [U]) (y' := (rowW b row)) (y'' := (colW a))
    (Adm := fun o => {h | o.2.1 h = o.2.2}) () f' hf' (fun U' => ?_) fun U' t' G g3 g4 => ?_).mono
    fun _ h => h.2
  · obtain ⟨op, h1, h2⟩ := early_runs 0 (fun q => (pts q).map pos) lv'.ℒ η εq εm cf
      (fun U => w (lv.state pos col U t)) (fun U => tm (lv.state pos col U t))
      (fun U => v (lv.state pos col U t)) ([U] ++ [U'])
    refine ⟨_, h2, fun ξ => ⟨pin ξ (view f'), fun c => complete_scale _ _ ?_⟩⟩
    have := deferred_complete (εq := 0) (εm := 0) cf _ _ _ _ f' (fun q =>
      e (lv.state pos col (op q) t) ξ _ q f' ⟨⟨g1, fun x hx =>
        (pass_congr lv y' (h1 q _ (List.mem_map_of_mem hx))).2 (g2 x)⟩, rfl⟩) c
    simp only [eqw_append] at this
    exact this
  · obtain ⟨f'', rfl⟩ := s₄ G
    obtain ⟨op, h1, h2⟩ := clear_runs (B := B) (H := H'') idx 1 (fun q => (pts' q).map pos') εq' εm' cf'
      (fun U => w' (lv'.state pos' col' U t')) (fun U => tm' (lv'.state pos' col' U t'))
      (fun U => v' (lv'.state pos' col' U t')) ([U] ++ [U'])
    rw [h2]
    exact ⟨f'', (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2
      (deferred_complete cf' idx _ _ _ f'' fun q => e' (lv'.state pos' col' (op q) t') q f''
        ⟨g3, fun x hx => (pass_congr lv' (rowW b row) (h1 q _ (List.mem_map_of_mem hx))).2 (g4 x)⟩))⟩

variable (hok : ∀ c, lv.ok (col c)) (hok' : ∀ c, lv'.ok (col' c))
  (hp : KeepsRank B pin 1 η) (hq : LastRound (fun q => {x | x ∈ pts q}) (lv.As - 1) εq)
  (hm : Merges cf εm) (hq' : LastRound (fun q => {x | x ∈ pts' q}) (lv'.As - 1) εq') (hm' : Merges cf' εm')
  (e : ∀ p ξ υ q f, Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f →
    (lv.eqs y'' Adm p (read (view f)) ∧ ∀ x ∈ pts q, lv.pass y' p (read (view f)) x) ∧
      pin ξ (view f) = υ)
  (e' : ∀ p q f, Meets idx (w' p q) (tm' p q) (v' p q) f →
    lv'.eqs (colW a) (fun o => {h | o.2.1 h = o.2.2}) p (read' f) ∧
      ∀ x ∈ pts' q, lv'.pass (rowW b row) p (read' f) x)
include hok hok' hp hq hm hq' hm' e e'

theorem two_listed (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) :
    KnowsListed lv.ℒ
      (twoIop lv lv' pos col pos' col' π η εq εm pts cf w tm v H'' idx εq' εm' pts' cf' w' tm' v') []
      (twoExt lv lv' pos col pos' col' y' row (read ∘ view) read') fun o => Rel o.1.1 := by
  refine iop_over_list lv pos hok (Us := []) (fun U st => ⟨_, iop_lift _ _, s st⟩) (read ∘ view)
    (ext := fun (o : lv'.Clear Unit (End F (a + b)) × _) Us =>
      lv'.solve (rowW b row) (lv'.state pos' col' (Us[1]?.getD default) o.1) (read' o.2)) fun U t => ?_
  refine iop_over lv' pos' hok' (Us := [U]) (y'' := (colW a)) (Adm := fun o => {h | o.2.1 h = o.2.2})
      (Rel := fun _ f => lv.Valid y' y'' Adm (lv.state pos col U t) (read (view f)))
      (fun U' _ => ?_) read' (ext := fun f _ => f) fun U' t' => ?_
  · obtain ⟨op, h1, h2⟩ := early_runs 0 (fun q => (pts q).map pos) lv'.ℒ η εq εm cf
      (fun U => w (lv.state pos col U t)) (fun U => tm (lv.state pos col U t))
      (fun U => v (lv.state pos col U t)) ([U] ++ [U'])
    refine ⟨_, h2, ?_⟩
    have := view_early (ℒ := lv'.ℒ) view hp hq hm (fun f => lv.eqs y'' Adm (lv.state pos col U t) (read f))
      (fun f => lv.pass y' (lv.state pos col U t) (read f)) _ _ _ _ fun ξ υ q f h =>
        have h := e (lv.state pos col (op q) t) ξ υ q f h
        ⟨⟨h.1.1, fun x hx => (pass_congr lv y' (h1 q _ (List.mem_map_of_mem hx))).1 (h.1.2 x hx)⟩, h.2⟩
    simp only [eqw_append] at this
    exact this
  · obtain ⟨op, h1, h2⟩ := clear_runs (B := B) (H := H'') idx 1 (fun q => (pts' q).map pos') εq' εm' cf'
      (fun U => w' (lv'.state pos' col' U t')) (fun U => tm' (lv'.state pos' col' U t'))
      (fun U => v' (lv'.state pos' col' U t')) ([U] ++ [U'])
    rw [Knows, h2]
    intro f
    refine (Proto.rbr_bind _ _).2 ((Proto.rbr_bind _ _).2 ?_)
    by_cases hf : lv'.Valid (rowW b row) (colW a) (fun o => {h | o.2.1 h = o.2.2}) (lv'.state pos' col' U' t') (read' f)
    · exact Proto.rbr_of_forall (fun _ => ⟨List.prefix_rfl, fun _ => hf⟩) _
    · exact (deferred_tables hq' hm'
        (fun f => lv'.eqs (colW a) (fun o => {h | o.2.1 h = o.2.2}) (lv'.state pos' col' U' t') (read' f))
        (fun f => lv'.pass (rowW b row) (lv'.state pos' col' U' t') (read' f)) idx _ _ _ (fun f q h =>
        have h := e' (lv'.state pos' col' (op q) t') q f h
        ⟨h.1, fun x hx => (pass_congr lv' (rowW b row) (h1 q _ (List.mem_map_of_mem hx))).1 (h.2 x hx)⟩) f hf).mono
        fun o ho => ⟨List.prefix_rfl, fun a => (ho a).elim⟩
end Two

section Labels
variable {Out' : Type} {P : ℝ≥0 → Prop}

lemma labels_bind {ι : Iop Pos Col Out} {f : Out → Iop Pos Col Out'} (h : Labels P ι)
    (h' : ∀ o, Labels P (f o)) : Labels P (ι.bind f) := by
  induction ι with
  | done o => exact h' o
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact ⟨h.1, fun c => ih c (h.2 c)⟩
  | commit _ ih => exact ih h
  | read _ _ _ ih => exact fun c => ih c (h c)

lemma labels_map {π : Proto Out} {f : Out → Out'} (h : Labels P (.lift π : Iop Pos Col Out)) :
    Labels P (.lift (π.bind fun o => .done (f o)) : Iop Pos Col Out') := by
  induction π with
  | done o => trivial
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact ⟨h.1, fun c => ih c (h.2 c)⟩

lemma labels_times {π : Proto Out} {ℓ : ℕ} (h : Labels (fun ε => P (ℓ * ε)) (.lift π : Iop Pos Col Out)) :
    Labels P (.lift (π.times ℓ) : Iop Pos Col Out) := by
  induction π with
  | done o => trivial
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact ⟨h.1, fun c => ih c (h.2 c)⟩

lemma labels_cube [Fintype F] (h : P (2 / Fintype.card F)) : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F F[X])
    (v : F), Labels P (.lift (cubeRounds n w v) : Iop Pos Col _)
  | 0, _, _ => trivial
  | n + 1, _, _ => fun _ => ⟨h, fun _ => labels_map (labels_cube h n _ _)⟩

lemma labels_read (j : ℕ) : ∀ xs : List Pos, Labels P (Iop.readAll (Col := Col) j xs)
  | [] => trivial
  | _ :: xs => fun _ => labels_bind (labels_read j xs) fun _ => trivial

lemma Labels.mono {P' : ℝ≥0 → Prop} {ι : Iop Pos Col Out} (h : Labels P ι) (e : ∀ ε, P ε → P' ε) :
    Labels P' ι := by
  induction ι with
  | done o => trivial
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact ⟨e _ h.1, fun c => ih c (h.2 c)⟩
  | commit _ ih => exact ih h
  | read _ _ _ ih => exact fun c => ih c (h c)

lemma ground_of {Str Ans : Type} [Fintype Ans] {g : ℝ≥0 → ℝ≥0} {ε : ℝ≥0} {ι : Iop Pos Col Out}
    (h : Labels (fun ε' => g ε' * ε' ≤ ε) ι) {fmt : ι.Format Str Ans} (hd : Decodes g ι fmt) :
    ι.Ground ε fmt := by
  induction ι with
  | done o => trivial
  | send _ _ ih => exact fun m => ih m (h m) (hd m)
  | coin _ _ _ ih => exact ⟨⟨_, by exact_mod_cast h.1, hd.1⟩, fun c => ih c (h.2 c) (hd.2 c)⟩
  | commit _ ih => exact ih h hd
  | read _ _ _ ih => exact fun c => ih c (h c) (hd c)
end Labels

theorem knows_compiled {Wit Str Lab Ext : Type} [Fintype Lab] [Fintype Ext] {g : ℝ≥0 → ℝ≥0} {ε : ℝ≥0}
    {ι : Iop Pos Col (Out × Prop)} {ext : Out → List (Pos → Col) → Wit} {Rel : Out → Wit → Prop}
    (h : Knows ι [] ext Rel) (hl : Labels (fun ε' => g ε' * ε' ≤ ε) ι)
    {fmt : ι.Format Str (Lab × Ext)} (hd : Decodes g ι fmt)
    (path : Pos → List Bool) {Inp : Type} [Fintype Inp] (tag : Inp → Query Col Lab (ℕ × Str)) {m : ℕ}
    {adv : Prog Inp (Lab × Ext)} (hn : adv.Bound m) :
    Pr (fun H : Inp → Lab × Ext => Fails ι fmt path ext Rel (adv.run tag H [])) ≤
      m * ε + 3 * m ^ 2 / (2 * Fintype.card Lab) := by
  refine le_trans ?_ (Iop.trees_sound ε.2 (good := fun o => o.1.2 → Rel o.1.1 (ext o.1.1 o.2))
    (h.mono fun _ a => a.2) fmt (ground_of hl hd) path tag hn)
  apply Pr_mono
  exact fun _ ⟨i, l, p, s, o, a, b, c, d⟩ => ⟨i, l, p, s, o, a, b, fun e => d (e c)⟩

end SeedParamCount
