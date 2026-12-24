import Join.SealList
import Join.SealFormatCalls
/-! Completeness after compiling: an honest closer's calls form a seal that the seal test accepts, on any total G' whose nonces reach
every event of positive chance. -/
open Finset Module Classical Polynomial
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems Seal BlockRowFolds PolyMultLevels PolyMultLevels.Iop
section
variable {O O' Bk Wd X A Lb Lab : Type} (N : ℕ∞)
/-- Some prover reaches good at all coins: coin sets nonempty and of size at most N, one root a round, no empty column,
positions below 2^32. -/
def Closes (good : O → List (ℕ → List Bk) → Prop) : Iop ℕ (List Bk) O → List (ℕ → List Bk) → Bool → Prop
  | .done o, Us, b => b = false ∧ good o Us
  | .send _ k, Us, b => ∃ m, Closes good (k m) Us b
  | @Iop.coin _ _ _ _ C _ k, Us, _ => (Nonempty C ∧ Fintype.card C ≤ N) ∧ ∀ c, Closes good (k c) Us false
  | .commit k, Us, b => b = false ∧ ∃ U, (∀ q, U q ≠ []) ∧ Closes good k (Us ++ [U]) true
  | .read j x k, Us, b => x < 2 ^ 32 ∧ ∃ U, Us[j]? = some U ∧ Closes good (k (U x)) Us b
variable {N}
theorem Closes.bind {G good} {f : O → Iop ℕ (List Bk) O'} (k : ∀ o Us, G o Us → Closes N good (f o) Us false) (p : Iop ℕ (List Bk) O) :
    ∀ {Us b}, Closes N G p Us b → Closes N good (p.bind f) Us b := by
  induction p with
  | done o => exact fun h => h.1 ▸ k _ _ h.2
  | send _ _ ih => exact fun h => h.imp fun m => ih m
  | coin _ _ _ ih => exact fun h => ⟨h.1, fun c => ih c (h.2 c)⟩
  | commit _ ih => exact fun h => ⟨h.1, h.2.imp fun _ => .imp_right ih⟩
  | read _ _ _ ih => exact fun h => ⟨h.1, h.2.imp fun _ => .imp_right (ih _)⟩
theorem Closes.fin {good} (p : Iop ℕ (List Bk) O) : ∀ {Us b}, Closes ⊤ good p Us b → ∀ᶠ n : ℕ in .atTop, Closes n good p Us b := by
  induction p with
  | done o => exact fun h => .of_forall fun _ => h
  | send _ _ ih => exact fun ⟨m, h⟩ => (ih m h).mono fun _ x => ⟨m, x⟩
  | coin _ C _ ih =>
    exact fun h => ((Filter.eventually_ge_atTop (Fintype.card C)).and (Filter.eventually_all.2 fun c => ih c (h.2 c))).mono
      fun _ x => ⟨⟨h.1.1, Nat.cast_le.2 x.1⟩, x.2⟩
  | commit _ ih => exact fun ⟨a, U, b, h⟩ => (ih h).mono fun _ x => ⟨a, U, b, x⟩
  | read _ _ _ ih => exact fun ⟨a, U, b, h⟩ => (ih _ h).mono fun _ x => ⟨a, U, b, x⟩
def Live : Proto O → Prop
  | .done _ => True
  | .send _ k => ∀ m, Live (k m)
  | @Proto.coin _ _ C _ k => Nonempty C ∧ ∀ c, Live (k c)
theorem Live.bind {f : O → Proto O'} (k : ∀ o, Live (f o)) {p : Proto O} : Live p → Live (p.bind f) := by
  induction p with
  | done o => exact fun _ => k o
  | send _ _ ih => exact fun h m => ih m (h m)
  | coin _ _ _ ih => exact fun h => ⟨h.1, fun c => ih c (h.2 c)⟩
theorem Live.map {p : Proto O} (h : Live p) (g : O → O') : Live (p.bind fun o => .done (g o)) := h.bind (f := fun o => .done (g o)) fun _ => trivial
theorem closes_lift {good Us} {p : Proto O} (n : Live p) (h : p.Complete (good · Us)) :
    Closes ⊤ good (Iop.lift p : Iop ℕ (List Bk) O) Us false := by
  induction p with
  | done o => exact ⟨rfl, h⟩
  | send _ _ ih => exact h.imp fun m => ih m (n m)
  | coin _ _ _ ih => exact ⟨⟨n.1, le_top⟩, fun c => ih c (n.2 c) (h c)⟩
theorem wins_lift {G good Us} {f : O → Iop ℕ (List Bk) O'} {p : Proto O} (n : Live p) (h : p.Complete G)
    (k : ∀ o, G o → Closes ⊤ good (f o) Us false) : Closes ⊤ good ((Iop.lift p).bind f) Us false :=
  Closes.bind (fun _ _ => id) _ (closes_lift n (h.mono k))
theorem wins_read {Us : List (ℕ → List Bk)} {j U} (e : Us[j]? = some U) : ∀ xs : List ℕ, (∀ x ∈ xs, x < 2 ^ 32) →
    Closes N (fun c Us' => Us' = Us ∧ ∀ x ∈ xs, c x = U x) (readAll j xs) Us false
  | [], _ => ⟨rfl, rfl, nofun⟩
  | x :: xs, h => by
    refine ⟨h _ (.head _), U, e, Closes.bind (fun c _ k => ?_) _ (wins_read e xs fun _ m => h _ (.tail _ m))⟩
    refine ⟨rfl, k.1, fun y m => ?_⟩
    by_cases z : y = x
    exacts [by simp [z], by simpa [z] using k.2 y ((List.mem_cons.1 m).resolve_left z)]
variable [Fintype A] (ν : Law A) (N) in
/-- Every message has a spelling in words, after those before it in its round; coin sets up to N are drawn at all. -/
def Fair : (π : Iop ℕ (List Bk) O) → π.Format (X × List Wd) A → List Wd → Prop
  | .done _, _, _ => True
  | .send _ k, f, pre => ∀ m, ∃ ws, (∀ s, pre ++ ws <+: s.2 → f.1 s = some m) ∧ Fair (k m) (f.2 m) (pre ++ ws)
  | @Iop.coin _ _ _ _ C _ k, f, _ => (Nonempty C ∧ Fintype.card C ≤ N → 0 < ν.P (f.1 · ≠ none)) ∧ ∀ c, Fair (k c) (f.2 c) []
  | .commit k, f, pre => Fair k f pre
  | .read _ _ k, f, pre => ∀ c, Fair (k c) (f c) pre
section
variable {g : Sq Lb Wd Bk Lab → Lab → Prop} (tot : ∀ w, ∃ k, g w k) (z : Lab)
include tot
theorem Sq.ev_all (t : Tm3 Lb) : ∃ k, Sq.Ev g t k := by
  induction t with
  | c0 => exact (tot _).imp fun _ => .c0
  | c1 _ _ i => exact i.elim fun _ a => (tot _).imp fun _ => .c1 a
  | c2 _ _ _ i j => exact i.elim fun _ a => j.elim fun _ b => (tot _).imp fun _ => .c2 a b
  | c3 _ _ _ _ i j m => exact i.elim fun _ a => j.elim fun _ b => m.elim fun _ c => (tot _).imp fun _ => .c3 a b c
include z
theorem Sq.tree {U : ℕ → List Bk} (ne : ∀ q, U q ≠ []) (h) : ∀ i, ∃ k, ∀ q, q / 2 ^ h = i → Sq.Opens g q k (U q) := by
  induction h with
  | zero =>
    intro i
    have : ∀ c : List Bk, c ≠ [] → ∃ k, Sq.Opens g i k c := fun c => by
      induction c using List.reverseRecOn with
      | nil => exact fun n => absurd rfl n
      | append_singleton c b ih =>
        by_cases e : c = []
        · subst e; exact fun _ => (tot (.col 0 0 0 true z b)).imp fun _ => .first
        · exact fun _ => (ih e).elim fun k x => (tot (.col 0 0 0 false k b)).imp fun _ y => .next y x
    exact (this _ (ne i)).imp fun _ x q e => by obtain rfl : q = i := by simpa using e
                                                exact x
  | succ h ih =>
    intro i
    obtain ⟨l, a⟩ := ih (2 * i)
    obtain ⟨r, b⟩ := ih (2 * i + 1)
    refine (tot (.node 0 (h + 1) 0 z l r)).imp fun _ y q e => .node y ?_
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at e
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases c : q / 2 ^ h % 2 = 1
    exacts [by simpa [c] using b q (by omega), by simpa [c] using a q (by omega)]
end
variable [Fintype A] [Fintype Lab] [Inhabited Wd] {tm : X → Tm3 Lb} {it : Function.Injective tm} {ν : Law A} {lab : A → Lab} {unif}
  {G : Sq Lb Wd Bk Lab → A} (luck : ∀ st d E, 0 < ν.P E → ∃ n, E (G (.round 0 0 st d n))) {π0 : Iop ℕ (List Bk) O} {f0}
include luck
theorem Closes.holds {good} (π : Iop ℕ (List Bk) O) : let V := Sq.wires Wd Bk it ν lab unif; let g := V.gr (some ∘ G); let op := V.Opens g
    ∀ f Us rs pre (r : Option Lab) l p st x, Closes N good π Us r.isSome → Fair N ν π f pre →
    List.Forall₂ (fun k U => ∀ q < 2 ^ 32, op k q (U q)) rs Us → V.Chain π0 f0 (some ∘ G) op l p → Sq.Back tm g st l [] (x, []) →
    (∀ s, s.1 = x → pre <+: s.2 → (∀ a p' rt, (∀ k ∈ r, rt = k) → Step op s rt a p' π f rs → Step op s rt a p' p.1 p.2.1 p.2.2) ∧
      (r = none → ∀ o, Ends op s rs o π f → Ends op s p.2.2 o p.1 p.2.1)) → ∃ o rs Us, V.Holds π0 f0 (some ∘ G) o rs ∧ good o Us := by
  intro V g op
  have tot : ∀ w, ∃ k, g w k := fun w => ⟨_, _, rfl, rfl⟩
  induction π with
  | done o => exact fun _ _ _ pre r _ _ _ x w _ _ c _ k => ⟨o, _, _, ⟨_, _, (x, pre), c, (k _ rfl List.prefix_rfl).2 (by simpa using w.1) o rfl, rfl⟩, w.2⟩
  | send _ _ ih =>
    rintro f Us rs pre r l p st x ⟨m, w⟩ y t c b k
    obtain ⟨ws, u, y⟩ := y m
    exact ih m _ _ _ _ _ _ _ _ _ w y t c b fun s e v => (k s e ((List.prefix_append _ _).trans v)).imp
      (fun k a p' rt e z => k a p' rt e ⟨m, u s v, z⟩) fun k e o z => k e o ⟨m, u s v, z⟩
  | commit _ ih =>
    rintro f Us rs pre (_ | r) l p st x ⟨n, U, ne, w⟩ y t c b k <;> cases n
    obtain ⟨rt, o⟩ := Sq.tree tot st ne 32 0
    exact ih _ _ _ _ (some rt) _ _ _ _ w y (List.rel_append t (.cons (fun q h => o q (Nat.div_eq_of_lt h)) .nil)) c b fun s e v =>
      ⟨fun a p' _ h z => (k s e v).1 a p' _ nofun (h rt rfl ▸ z), nofun⟩
  | read j q _ ih =>
    rintro f Us rs pre r l p st x ⟨lt, U, e, w⟩ y t c b k
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have jr := t.length_eq ▸ jl
    have o := t.get jr jl q lt
    exact ih _ _ _ _ _ _ _ _ _ _ w (y _) t c b fun s e v => (k s e v).imp
      (fun k a p' rt e z => k a p' rt e ⟨_, _, List.getElem?_eq_getElem jr, o, z⟩) fun k e o' z => k e o' ⟨_, _, List.getElem?_eq_getElem jr, o, z⟩
  | coin _ _ nx ih =>
    intro f Us rs pre r l p st x w y t c b k
    obtain ⟨st, b⟩ : ∃ st, Sq.Back tm g st l r.toList (x, pre) := by
      obtain ⟨st, b⟩ : ∃ st, Sq.Back tm g st l [] (x, pre) := by
        clear k y
        induction pre using List.reverseRecOn with
        | nil => exact ⟨_, b⟩
        | append_singleton _ d i => exact i.elim fun s u => (tot (.absorb 0 s d)).imp fun _ v => .abs v u
      cases r; exacts [⟨_, b⟩, (tot (.root 0 st _ 0)).imp fun _ v => .root v b]
    obtain ⟨n, e⟩ := luck st default _ (y.1 w.1)
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 e
    exact ih d _ _ _ _ none _ ⟨nx d, f.2 d, rs⟩ _ none (w.2 d) (y.2 d) t (c.step (.mk b) rfl ((k _ rfl (List.prefix_append _ _)).1 _ _ _
      (by rintro _ rfl; rfl) ⟨d, e, rfl⟩)) (.rnd ⟨_, rfl, rfl⟩) fun _ _ _ => ⟨fun _ _ _ _ => id, fun _ _ => id⟩
end

section
variable {K O O' : Type} [Field K] [Fintype K]
def LiveV (π : K → Proto (O × K)) : Prop := ∀ v, Live (π v)
theorem LiveV.seq {π : K → Proto (O × K)} {f : O → K → Proto (O' × K)} (h : LiveV π) (k : ∀ o, LiveV (f o)) : LiveV (seq π f) :=
  fun v => (h v).bind fun _ => k _ _
theorem live_ret (o : O) (g : K → K) : LiveV (ret o g) := fun _ => trivial
theorem live_quad (d mk) (κ : K → K) : LiveV (quad d mk κ) := fun _ _ => ⟨⟨0⟩, fun _ => trivial⟩
theorem live_rounds : ∀ n (π : Fin n → K → Proto (K × K)), (∀ i, LiveV (π i)) → LiveV (rounds n π)
  | 0, _, _ => live_ret _ _
  | n + 1, _, h => (h 0).seq fun _ => (live_rounds n _ fun _ => h _).seq fun _ => live_ret _ _
theorem live_closing (e) : LiveV (closing (F := K) e) := fun _ _ => ⟨⟨0⟩, fun _ => trivial⟩
theorem live_cross : ∀ k n (p : K), LiveV (cross k n p)
  | 0, _, _ => (live_closing _).seq fun _ => live_ret _ _
  | k + 1, _, _ => (live_quad _ _ _).seq fun _ => (live_cross k _ _).seq fun _ => live_ret _ _
variable {U M M' : Type} [Fintype U] {W : U → Type} [∀ u, AddCommGroup (W u)] [∀ u, Module K (W u)] [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M'] {n : U → ℕ} {j e l : ℕ}
theorem live_eqAll (has : U → Prop) (r : Pts K n) : ∀ l, LiveV (eqAll has l r)
  | [] => live_ret _ _
  | _ :: l => LiveV.seq (by split_ifs; exacts [live_rounds _ _ fun _ => live_quad _ _ _, live_ret _ _]) fun _ =>
      (live_eqAll has r l).seq fun _ => live_ret _ _
theorem live_depths (lv : ∀ u, Cube (n u) → Prop) (us) : ∀ (l : List (Depth K W)) s, LiveV (depths lv us l s)
  | [], _ => live_ret _ _
  | _ :: l, _ => LiveV.seq ((live_ret _ _).seq fun _ => (live_eqAll _ _ _).seq fun _ => LiveV.seq
      (by split_ifs; exacts [live_cross _ _ _, live_ret _ _]) fun _ => live_ret _ _) (live_depths lv us l)
theorem live_stage (L : Layer K M' M j e) (s : (Fin l → K) × Dual K M) : LiveV (L.stage s) := (live_ret _ _).seq fun _ =>
  (live_rounds _ _ fun _ => live_quad _ _ _).seq fun _ => (live_rounds _ _ fun _ => live_quad _ _ _).seq fun _ =>
    (live_closing _).seq fun _ => live_ret _ _
theorem live_tower (LA : ℕ → Layer K M' M j e) (LB : ℕ → Layer K M M' j e) : ∀ d (s : (Fin l → K) × Dual K M), LiveV (tower LA LB d s)
  | 0, _ => live_ret _ _
  | d + 1, _ => (live_stage _ _).seq fun _ => (live_stage _ _).seq (live_tower LA LB d)
theorem live_switch : ∀ m q (s : ℕ → Dual K M) v, Live (switch m q s v)
  | 0, _, _, _ => trivial
  | m + 1, _, _, _ => fun _ => ⟨⟨0⟩, fun _ => live_switch m _ _ _⟩
theorem live_cube : ∀ n (w : (Fin n → Bool) → Dual K M) v, Live (cubeRounds n w v)
  | 0, _, _ => trivial
  | n + 1, _, _ => fun _ => ⟨⟨0⟩, fun _ => (live_cube n _ _).map _⟩
theorem live_front {K' St Y J : Type} [Algebra F2 K] [Field K'] [Fintype K'] [Algebra F2 K'] [Fintype St] [Fintype Y] [Fintype J]
    (T : Plan K K' St l) (m) (es : J → K) (loc : Cube l × St → Option (Y × J)) : Live (T.front m es loc) := by
  refine Live.bind (fun _ => (live_switch _ _ _ _).map _) ⟨⟨0⟩, fun c => (?_ : LiveV (T.rest c)) 0⟩
  unfold Plan.rest
  refine (live_depths _ _ _ _).seq fun _ => LiveV.seq ?_ fun _ _ => (live_tower T.LA T.LB _ _ _).map _
  exact (live_ret _ _).seq fun _ => (live_rounds _ _ fun _ => live_quad _ _ _).seq fun _ => live_ret _ _
variable {B Bk : Type} [Field B] [Fintype B] [Algebra B K]
theorem live_run (l : Lvl B K) [Nonempty l.Z] {τ} (a b c) : ∀ {h} (z : l.c.Pts τ (h + 1)) v s w cl, Live (l.run a b c z v s w cl)
  | 0, _, _, _, _, _ => fun _ => ⟨inferInstance, fun _ => Live.map (p := l.tail _ _ _ _ _) (fun _ => ⟨⟨0⟩, fun _ => by
      refine (live_cube _ _ _).bind fun _ => ?_
      exact fun _ => ⟨inferInstance, fun _ => trivial⟩⟩) _⟩
  | _ + 1, _, _, _, _, _ => fun _ => ⟨⟨0⟩, fun _ _ => (live_run l a b c _ _ _ _ _).map _⟩
/-- After a true claim on honest words the stage can be closed. -/
def Shuts {Y : Type} (ι : IStage ℕ (List Bk) K Y) (Hon : (Y → K) → Prop) : Prop := ∀ Us cl φ, Hon φ →
  (∀ U, Closes ⊤ (fun c Us' => Us' = Us ++ [U] ∧ c.1 ∧ c.2.1 φ = c.2.2) cl (Us ++ [U]) false) →
  Closes ⊤ (fun o _ => o.1) (ι Us.length cl) Us false
/-- Columns in the class p can be written. -/
def Writes {C : Type} (pos : B → ℕ) (rd : List Bk → C) (p : C → Prop) : Prop := (∀ x, pos x < 2 ^ 32) ∧
  ∀ U0 : B → C, (∀ x, p (U0 x)) → ∃ U : ℕ → List Bk, (∀ q, U q ≠ []) ∧ ∀ x, rd (U (pos x)) = U0 x
theorem read_pts {pos : B → ℕ} (h : ∀ x, pos x < 2 ^ 32) {Us : List (ℕ → List Bk)} {j U} (e : Us[j]? = some U) {t} (x : Fin t → B) {good}
    {f : _ → Iop ℕ (List Bk) O} (k : ∀ c, (∀ i, c (pos (x i)) = U (pos (x i))) → Closes ⊤ good (f c) Us false) :
    Closes ⊤ good ((readAll j (List.ofFn fun i => pos (x i))).bind f) Us false :=
  Closes.bind (fun c _ z => z.1 ▸ k c fun i => z.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)) _
    (wins_read e _ fun _ m => (List.mem_ofFn.1 m).elim fun _ z => z ▸ h _)
theorem shuts_last (L : Last B K) (h2 : 2 ≤ L.c) (he : ∀ j g, L.ent j g = g.coeff j) (D As m ε₁ εζ εγ εq) {Q : Type} [Fintype Q]
    [Nonempty Q] {t} (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ D) {pos} {rd : List Bk → _} (w : Writes pos rd fun _ => True) :
    Shuts (ilast L D As m ε₁ εζ εγ εq pts pos rd) fun φ => ∀ y : L.Words, y.1.1 ∉ Set.range L.idx → φ y = 0 := by
  intro Us cl φ hon h
  have : Finite (Dual K (L.Words → K)) := Module.finite_of_finite K
  have := Fintype.ofFinite {c : Prop × Dual K (L.Words → K) × K // c.1 ∧ c.2.1 φ = c.2.2}
  have z := L.ne.to_subtype
  obtain ⟨⟨D', U0⟩, k⟩ := StageTowerChecks.last_comp L h2 he D As m ε₁ εζ εγ εq pts hp
    (.coin 0 {c : Prop × Dual K (L.Words → K) × K // c.1 ∧ c.2.1 φ = c.2.2} fun c => .done c.1) φ hon fun c => c.2
  obtain ⟨U, ne, e⟩ := w.2 U0 fun _ => trivial
  refine ⟨rfl, U, ne, ⟨⟨fun _ => (z.some, 0)⟩, le_top⟩, fun s => (k s).imp fun v k => Closes.bind (fun c _ x => ?_) _ (h U)⟩
  rw [x.1]
  refine wins_lift (live_cube _ _ _) ((Proto.complete_bind _ _).1 (k ⟨c, x.2⟩)) fun o k =>
    wins_lift (live_cube _ _ _) ((Proto.complete_bind _ _).1 k) fun o' k => k.imp fun p k => ⟨⟨z, le_top⟩, fun ζ => (k ζ).imp fun v' k =>
      ⟨⟨inferInstance, le_top⟩, fun γ => (k γ).imp fun g k => ⟨⟨inferInstance, le_top⟩, fun q => read_pts w.1 (U := U) (by simp) _ fun c y => ?_⟩⟩⟩
  refine ⟨rfl, (k q).imp_right (.imp_right (.imp_right fun a i => mem_filter.2 ⟨hp q i, ?_⟩))⟩
  simpa only [Last.Pass, y, e] using (mem_filter.1 (a i)).2
theorem shuts_inner (l : Lvl B K) (he : 0 < l.e) [Nonempty l.Z] {Ξ Q J X : Type} [Fintype Ξ] [Nonempty Ξ] [Fintype Q] [Nonempty Q]
    [Fintype J] [Fintype X] {τ r t a m : ℕ} (z : Ξ → l.c.Pts τ (r + 1)) (εs εf εχ ε₈ εq) (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ l.c.Dom) (hm : finrank B K = 2 ^ m) (e : Basis J B K)
    (es : J → K) (hes : ∀ j j', Algebra.trace B K (es j * e j') = if j' = j then 1 else 0) (bas : J → X → B[X]) {up Hon}
    (hup : Shuts up Hon) (span : ∀ G : B[X], G.degree < l.N₁ → ∃ φ, Hon φ ∧ readG e bas φ = G) {pos} {rd : List Bk → _} {rows}
    (w : Writes pos rd fun c : FoldTowerTests.Tab (r + 1) K => ∀ b ∉ rows, c b = 0) :
    Shuts (iinner l a m z εs εf εχ ε₈ εq pts es bas pos rd up) fun φ => ∀ y, y.1 ∉ (rows : Set _) → φ y = 0 := by
  intro Us cl T hon h
  let φ : FoldTowerTests.Tab (r + 1) l.c.Row := fun b I => T (b, I)
  obtain ⟨U, ne, u⟩ := w.2 (fun x b => (l.c.poly (φ b)).eval (algebraMap B K x)) fun x b n => by
    simp [show φ b = 0 from funext fun I => hon _ n, FoldTowerTests.Code.poly]
  refine ⟨rfl, U, ne, ⟨inferInstance, le_top⟩, fun ξ => ⟨(fun t => l.c.val (z ξ t) φ, fun t => l.c.val (l.c.rest (z ξ) t) (FoldTowerTests.slope l.c.lag φ)),
    Closes.bind (fun c _ x => ?_) _ (h U)⟩⟩
  have k := StageTowerChecks.run_complete l he εf εχ ε₈ (z ξ) φ (c.2.1.comp words)
  rw [show (c.2.1.comp words) φ = c.2.2 from x.2.2] at k
  rw [x.1]
  refine wins_lift (live_run _ _ _ _ _ _ _ _ _) k fun o ⟨t1, G, g1, g2⟩ => ?_
  obtain ⟨ψ, p1, rfl⟩ := span G g1.1
  rw [show Us.length + 1 = (Us ++ [U]).length by simp]
  refine Closes.bind (fun _ _ y => by exact ⟨rfl, x.2.1, t1, y⟩) _ (hup _ _ ψ p1 fun U' => ⟨⟨inferInstance, le_top⟩, fun b =>
    read_pts w.1 (U := U) (by simp) _ fun c' y => wins_lift (live_switch _ _ _ _) ?_ fun _ z => ⟨rfl, rfl, hp _, z⟩⟩)
  have := (Proto.complete_bind _ _).1 (StageTowerChecks.hand_complete εq o.2 (fun x => FoldTowerTests.foldAll l.c.lag o.1 fun b =>
    (l.c.poly (φ b)).eval (algebraMap B K x)) pts hp hm e es hes bas ψ g1 g2 b)
  simpa only [Lvl.End.right, y, u, Proto.Complete] using this
end
end LoggedLedger
