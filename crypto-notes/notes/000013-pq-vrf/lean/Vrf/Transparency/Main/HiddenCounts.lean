import Vrf.Transparency.Proof.Hidden.Counts
import Vrf.Transparency.Main.Fresh
/-! # The calls of the distinguishers of Theorem 4 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating Function
variable {X Key S F Sh C Sd Z P K α τ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) {b : Bool} [Inhabited C]

/-! ## Weights -/
def backW (o : Family → ℕ) (wp wl wq : ℕ) : BQ X S F Sh C P Sd Z N → ℕ
  | .pass x => o (family x) | .pub .. => wp | .label .. => wl | .key _ => 0 | .prove .. => wq
def midW (o : Family → ℕ) (wp wl wq ws : ℕ) : Mid X S F Sh C P Sd Z N → ℕ := Sum.elim (backW o wp wl wq) fun _ => ws
def callW (o : Family → ℕ) (wl wq ws : ℕ) : Call (All X S F C P Sd Z) X F C N → ℕ
  | .pass x => o (family x) | .put .. => o .args + wl + ws | .audit _ => wq | .lookup _ => o .args + wl + wq | _ => 0
def putW : Call (All X S F C P Sd Z) X F C N → ℕ | .put .. => 1 | _ => 0
variable {o : Family → ℕ} {wp wl wq ws a s n : ℕ}
theorem cost_back (q) : Costs (midW o wp wl wq ws) (back' q : Server X Key S F Sh C P Sd V N _) (backW o wp wl wq q) := .call le_rfl
theorem cost_hash (x) : Costs (midW o wp wl wq ws) (hashOf x : Server X Key S F Sh C P Sd V N _) (o .args) := .map _ (cost_back _)
theorem cost_place (j : Fin N) (p x y z k com e) :
    Costs (midW o wp wl wq ws) (place dig first hidden j p x y z k com e : Server X Key S F Sh C P Sd V N _) ws :=
  Costs.bind (m := 0) (.call le_rfl) fun _ => .pure _
variable (hA : ∀ r, r.length ≤ a → (cutA r).length ≤ s) (hC : ∀ r, r.length ≤ a → (cut r).length ≤ s)
include hA hC
theorem cost_carry (π₀) (t : Desk X Key S F C N) (j p r) (h : t.items.length ≤ a) (h' : r.length ≤ a) : Costs (midW o wp wl wq ws)
    (carry (V := V) (P := P) (Sd := Sd) c dig le cutA cut first π₀ t j p r) (wq + (o .challenges + (2 * a * (o .args + wl) + 3 * s * wq))) := by
  rw [carry_eq]
  refine .map _ ((cost_back _).bind fun _ => (cost_back _).bind fun γ => Costs.bind (.le (.each _ fun _ =>
    (cost_hash _).bind fun _ => Costs.bind (m := 0) (cost_back _) fun _ => .pure _) (Nat.mul_le_mul_right _ (by omega))) fun m => .map _ ?_)
  have one {β} {l : List β} {f : β → _} {i j u} (h : l.length ≤ s) : Costs (midW o wp wl wq ws)
      (l.mapM fun x => (back' (.prove (f x) i j u) : Server X Key S F Sh C P Sd V N (Option P))) (s * wq) :=
    (Costs.mapM (n := wq) l fun _ => cost_back _).le (Nat.mul_le_mul_right _ h)
  refine ((one (hC _ ?_)).bind fun _ => (one (hC _ ?_)).bind fun _ => (one (hA _ ?_)).bind (m := 0) fun _ => .pure _).le (by ring_nf; rfl)
  all_goals simpa [sorted]
theorem cost_step (q) (t : Desk X Key S F C N) (k : ℕ) (v : putW q ≤ k)
    (i : t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a) :
    let R := wq + (wp + (a * wl + (a * ws + (wq + (o .challenges + (2 * a * (o .args + wl) + 3 * s * wq))))))
    let μ (t : Desk X Key S F C N) := if t.dead then 0 else (N - 1 - t.gen) * R
    ∃ x d, Costs (midW o wp wl wq ws) (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) x ∧
      Leaves (fun r => (r.2.slots.length ≤ r.2.items.length ∧ r.2.items.length + (k - putW q) ≤ a) ∧ μ r.2 ≤ d)
        (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) ∧ x + d ≤ callW o wl wq ws q + μ t := by
  intro R μ
  have same {j} : (t.slots.length ≤ t.items.length ∧ t.items.length + (k - j) ≤ a) ∧ μ t ≤ μ t := ⟨⟨i.1, by omega⟩, le_rfl⟩
  have dead {j d} : (t.slots.length ≤ t.items.length ∧ t.items.length + (k - j) ≤ a) ∧ μ { t with dead := true } ≤ d := ⟨same.1, Nat.zero_le _⟩
  cases q with
  | pass q => exact ⟨_, _, .map _ (cost_back _), Hop.leaves_map _ fun _ => same, le_rfl⟩
  | put new x₀ x₁ com e =>
    replace v : 1 ≤ k := v
    refine ⟨_, _, ?_, ?_, le_rfl⟩ <;> rw [server_put] <;> split
    · exact .pure _
    · rcases t.slots.find? _ with _ | s
      · refine Costs.le ((cost_hash _).bind fun _ => (cost_back _).bind (m := ws) fun _ => ?_) (add_assoc ..).ge
        split; exacts [.pure _, .map _ (cost_place ..)]
      · simp only [Option.elim, renew]; split; exacts [.pure _, .map _ ((cost_place ..).le (Nat.le_add_left ..))]
    · exact same
    · rcases t.slots.find? _ with _ | s
      · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
        split; exact dead
        exact fun _ => ⟨by simp [joined, putW]; omega, le_rfl⟩
      · simp only [Option.elim, renew]; split; exact dead
        exact fun _ => ⟨by simp [updated, putW]; omega, le_rfl⟩
  | audit ys =>
    refine ⟨_, _, ?_, ?_, le_rfl⟩ <;> rw [server] <;> split
    exacts [.pure _, .map _ (cost_back _), same, Hop.leaves_map _ fun _ => same]
  | lookup x =>
    refine ⟨_, _, ?_, ?_, le_rfl⟩ <;> rw [server] <;> split
    · exact .pure _
    · exact Costs.le ((cost_hash _).bind fun _ => (cost_back _).bind fun _ => (cost_back _).bind (m := 0) fun _ => .pure _) (add_assoc ..).ge
    · exact same
    · exact fun _ _ _ => same
  | rotate e =>
    rw [server_rotate]; split; swap; exact ⟨0, _, .pure _, same, le_rfl⟩
    rename_i g
    refine ⟨R, (N - 1 - (t.gen + 1)) * R, ?_, ?_, ?_⟩
    · refine (cost_back _).bind fun _ => (cost_back _).bind fun p => Costs.bind_leaves (.le (.mapM _ fun _ => cost_back _)
        (Nat.mul_le_mul_right _ (by omega))) (leaves_labels first _ t.slots) fun ys hy => ?_
      split; exact .pure _
      refine Costs.bind_leaves (.le (.mapM _ fun _ => .map _ (cost_place ..)) (Nat.mul_le_mul_right _ (by simp; omega)))
        (leaves_anchors dig first hidden _ p e _) fun r hr => cost_carry c dig le cutA cut first hA hC _ _ _ _ _ (by omega) ?_
      have := hr.length_eq; simp at this; omega
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun p _ => Hop.leaves_bind (leaves_labels first _ t.slots) fun ys hy => ?_
      split; exact dead
      refine Hop.leaves_bind (leaves_anchors dig first hidden _ p e _) fun r hr =>
        leaves_mono (leaves_carry c dig le cutA cut first _ t _ p r) fun x e => ?_
      have := hr.length_eq
      rw [show x.2 = _ from e]; simp [turned, μ, g.1] at this ⊢; omega
    · have := g.2
      simp only [μ, g.1, callW, show N - 1 - t.gen = N - 1 - (t.gen + 1) + 1 by omega]; simp [add_mul, add_comm]
  | steal j =>
    refine ⟨0, _, ?_, ?_, le_rfl⟩ <;> rw [server] <;> split
    exacts [.map _ (cost_back _), .pure _, Hop.leaves_map _ fun _ => same, same]
theorem cost_run [NeZero N] {A : Attacker X Key S F Sh C P Sd V N} {u l : ℕ} {q : Family → ℕ} (h : A.Makes a u l q) :
    Costs (midW o wp wl wq ws) (run c dig le cutA cut first hidden b A) (wp + ((o .keys * q .keys + o .points * q .points +
      o .challenges * q .challenges + o .args * q .args + o .proofs * q .proofs + (o .args + wl + ws) * a + wq * u + (o .args + wl + wq) * l) +
      (N - 1) * (wq + (wp + (a * wl + (a * ws + (wq + (o .challenges + (2 * a * (o .args + wl) + 3 * s * wq))))))))) := by
  have f x := (Costs.iff.2 (h.2.2.2 x)).mul (o x)
  refine (cost_back _).bind fun p => .map _ (Costs.le (Costs.serve_store (Inv := fun k (t : Desk X Key S F C N) => t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a)
    (s := ⟨0, p, [], [], fun _ => [], false⟩)
    (μ := fun t => if t.dead then 0 else (N - 1 - t.gen) * (wq + (wp + (a * wl + (a * ws + (wq + (o .challenges + (2 * a * (o .args + wl) + 3 * s * wq))))))))
    (w := callW o wl wq ws) (v := putW) (fun q t k => cost_step c dig le cutA cut first hidden hA hC q t k) (((((((((f .keys).add (f .points)).add (f .challenges)).add (f .args)).add (f .proofs)).add
      ((Costs.iff.2 h.1).mul (o .args + wl + ws))).add ((Costs.iff.2 h.2.1).mul wq)).add ((Costs.iff.2 h.2.2.1).mul (o .args + wl + wq))).mono (fun x => ?_) le_rfl)
    ((Costs.iff.2 h.1).mono (fun x => by cases x <;> rfl) le_rfl) (by simp)) (by simp))
  cases x <;> simp [callW]
  generalize family _ = y; cases y <;> simp
omit hA hC

/-! ## Generations begin before they are used -/
variable (Key V) in
def begunM : Order (Mid.Ans X Key S F Sh C P Sd V N) (List (Fin N × Bool)) :=
  ⟨fun q => begunOk (down q), fun q m _ => begunNext (down q) m⟩
def Still (m : List (Fin N × Bool)) (p : Server X Key S F Sh C P Sd V N α) : Prop := (begunM Key V).Keeps (fun _ m' => m' = m) p m
theorem Still.bind {β m} {p : Server X Key S F Sh C P Sd V N α} {f : α → Server X Key S F Sh C P Sd V N β} (h : Still m p) (h' : ∀ a, Still m (f a)) :
    Still m (p >>= f) := Order.Keeps.bind h fun a _ e => e ▸ h' a
theorem Still.mapM {β m} {f : α → Server X Key S F Sh C P Sd V N β} (h : ∀ a, Still m (f a)) (l : List α) : Still m (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => rfl
theorem Still.each {β m} : ∀ (n : ℕ) {f : Fin n → Server X Key S F Sh C P Sd V N β}, (∀ a, Still m (f a)) → Still m (each n f)
  | 0, _, _ => rfl
  | n + 1, f, h => by rw [each_succ]; exact (h 0).bind fun _ => (each n fun i => h i.succ).bind fun _ => rfl
theorem server_begun (q) (t : Desk X Key S F C N) (m) (h : (t.gen, decide (first ≤ t.gen)) ∈ m) : (begunM Key V).Keeps
    (fun r m => (r.2.gen, decide (first ≤ r.2.gen)) ∈ m) (server (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) m := by
  cases q with
  | pass q => exact ⟨trivial, fun _ => h⟩
  | put new x₀ x₁ com e =>
    rw [server_put]; split; exact h
    rcases t.slots.find? _ with _ | s
    · refine ⟨trivial, fun _ => ⟨h, fun _ => ?_⟩⟩
      change (begunM Key V).Keeps _ (ite ..) m
      split; exacts [h, ⟨h, fun _ => h⟩]
    · simp only [Option.elim, renew]; split; exacts [h, ⟨h, fun _ => h⟩]
  | audit ys => rw [server]; split; exacts [h, ⟨trivial, fun _ => h⟩]
  | lookup x => rw [server]; split; exacts [h, ⟨trivial, fun _ => ⟨h, fun _ => ⟨trivial, fun _ => h⟩⟩⟩]
  | steal j => rw [server]; split; exacts [⟨trivial, fun _ => h⟩, h]
  | rotate e =>
    rw [server_rotate]; split; swap; exact h
    generalize (⟨_, _⟩ : Fin N) = j
    refine ⟨trivial, fun _ => ⟨trivial, fun p => ?_⟩⟩
    have g : (j, decide (first ≤ j)) ∈ (j, decide (first ≤ j)) :: m := List.mem_cons_self
    have h' := List.mem_cons_of_mem (j, decide (first ≤ j)) h
    change (begunM Key V).Keeps _ (labels .. >>= _) (_ :: m); generalize _ :: m = m at g h'
    refine Order.Keeps.bind (Still.mapM (m := m) (fun _ => ?_) _) fun ys _ e => e ▸ ?_
    · exact ⟨g, fun _ => rfl⟩
    split; exact h'
    refine Order.Keeps.bind (Still.mapM (m := m) (fun _ => ?_) _) fun r _ e => e ▸ ?_
    · exact ⟨g, fun _ => rfl⟩
    rw [carry_eq]
    refine .map (Order.Keeps.mono (Post := fun _ m' => m' = m) ?_ fun _ _ e => e ▸ g)
    refine ⟨trivial, fun _ => ⟨trivial, fun _ => Still.bind (m := m) (p := masks ..) (Still.each _ fun _ => ?_) fun _ => .map ?_⟩⟩
    · exact ⟨trivial, fun _ => ⟨g, fun _ => rfl⟩⟩
    iterate 3 (refine Still.bind (Still.mapM (fun _ => ?_) _) fun _ => ?_; exact ⟨trivial, fun _ => rfl⟩)
    rfl
theorem run_begun [NeZero N] (A : Attacker X Key S F Sh C P Sd V N) :
    (begunM Key V).Keeps (fun _ _ => True) (run c dig le cutA cut first hidden b A) [] :=
  ⟨trivial, fun _ => Order.Keeps.map ((Order.Keeps.serve (J := fun t m => (t.gen, decide (first ≤ t.gen)) ∈ m)
    (server_begun c dig le cutA cut first hidden) A List.mem_cons_self).mono fun _ _ _ => trivial)⟩

/-! ## The three ways to seal -/
/-- The step keeps the order and weighs no more than the call. -/
def Cheap (o : Family → ℕ) (wp wl wq : ℕ) (x : Mid X S F Sh C P Sd Z N) (p : Below X Key S F Sh C P Sd V N α) : Prop :=
  Costs (backW o wp wl wq) p (midW o wp wl wq (o .points + (o .args + wl)) x) ∧
    ∀ m, begunOk (down x) m → begun.Keeps (fun _ m' => m' = begunNext (down x) m) p m
def Fine (o : Family → ℕ) (wp wl wq n : ℕ) (p : Below X Key S F Sh C P Sd V N α) : Prop :=
  Costs (backW o wp wl wq) p n ∧ begun.Keeps (fun _ _ => True) p []
theorem Cheap.map {β x} {p : Below X Key S F Sh C P Sd V N α} (f : α → β) (h : Cheap o wp wl wq x p) : Cheap o wp wl wq x (f <$> p) :=
  ⟨h.1.map _, fun m k => .map (h.2 m k)⟩
theorem cheap_call (q) : Cheap o wp wl wq (.inl q) (call q : Below X Key S F Sh C P Sd V N _) := ⟨.call le_rfl, fun _ k => ⟨k, fun _ => rfl⟩⟩
theorem cheap_first (j l h p y) : Cheap o wp wl wq (.inr (j, l, h, p, y)) (firstPoint p y : Below X Key S F Sh C P Sd V N _) :=
  ⟨.map _ (.call (by simp [midW, backW, family]; omega)), fun _ _ => ⟨trivial, fun _ => rfl⟩⟩
theorem cheap_seal (j l h p y) {v : Below X Key S F Sh C P Sd V N _} (e : v = points p y ∨ ∃ a, v = pure a) :
    Cheap o wp wl wq (.inr (j, l, h, p, y)) (v >>= sealAt c j l p y) := by
  have this (a) : Costs (backW o wp wl wq) (sealAt c j l p y a : Below X Key S F Sh C P Sd V N _) (o .args + wl) :=
    (Costs.map _ (.call le_rfl)).bind fun _ => Costs.bind (m := 0) (.call le_rfl) fun _ => .pure _
  obtain rfl | ⟨a, rfl⟩ := e
  · exact ⟨(Costs.call le_rfl).bind this, fun _ k => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨k, fun _ => rfl⟩⟩⟩⟩
  · exact ⟨(this a).le (Nat.le_add_left ..), fun _ k => ⟨trivial, fun _ => ⟨k, fun _ => rfl⟩⟩⟩
theorem cheap_points (z) {v : Below X Key S F Sh C P Sd V N _} (e : v = points z.1 z.2 ∨ ∃ a, v = pure a) : Cheap o wp wl wq (.inl (pt z)) v := by
  obtain rfl | ⟨a, rfl⟩ := e
  exacts [cheap_call _, ⟨.pure _, fun _ _ => rfl⟩]
variable {T : Server X Key S F Sh C P Sd V N α} (h : Costs (midW o wp wl wq (o .points + (o .args + wl))) T n)
  (k : (begunM Key V).Keeps (fun _ _ => True) T [])
include h k
theorem fine_serve {g : (x : Mid X S F Sh C P Sd Z N) → τ → Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × τ)}
    (hg : ∀ x t, Cheap o wp wl wq x (g x t)) (t) : Fine o wp wl wq n (Prod.fst <$> T.serve g t) := by
  refine ⟨.map _ (h.serve (fun x t => (hg x t).1) t), .map ?_⟩
  clear h; generalize [] = m at k
  induction T generalizing t m with
  | ret a => trivial
  | draw l f ih => exact fun x => ih x t m (k x)
  | ask x f ih => exact ((hg x t).2 m k.1).bind fun r _ e => e ▸ ih r.1 r.2 _ (k.2 _)
theorem fine_sealed : Fine o wp wl wq n (sealed c T) := by
  have := fine_serve h k (τ := Unit) (g := fun x t => (·, t) <$> sealed c (call x)) (fun x t => .map _ (by
    rcases x with q | ⟨j, l, d, p, y⟩; exacts [cheap_call q, by simpa [sealed] using cheap_seal c j l d p y (.inl rfl)])) ()
  rwa [serve_still, Functor.map_map, show (fun a : α => (a, ()).1) = id from rfl, id_map, show T.via _ = sealed c T by simp [sealed]] at this
theorem fine_planted (i w) : Fine o wp wl wq n (planted c i w T) := by
  refine fine_serve h k (fun x t => ?_) _
  rcases x with (((((_ | z | _) | _) | _) | _ | _ | _ | _) | ⟨j, l, d, p, y⟩)
  case inr =>
    refine .map _ ?_; dsimp only; split_ifs
    · exact ⟨(Costs.call le_rfl).bind fun _ => ((Costs.map _ (.call le_rfl)).bind (m := 0) fun _ => by exact fun _ _ => trivial).le (Nat.le_add_right ..),
        fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ _ => rfl⟩⟩⟩
    · exact .map _ (cheap_first ..)
    · exact cheap_seal c _ _ _ _ _ (.inr ⟨_, rfl⟩)
    · exact cheap_seal c _ _ _ _ _ (.inl rfl)
  case inl.pass.inl.inl.inr.inl => exact .map _ (cheap_points z (by dsimp only; split; exacts [.inr ⟨_, rfl⟩, .inl rfl]))
  all_goals exact .map _ (cheap_call _)
theorem fine_plantedAll (ws) : Fine o wp wl wq n (plantedAll c ws T) := by
  refine fine_serve h k (fun x t => ?_) _
  rcases x with (((((_ | z | _) | _) | _) | _ | _ | _ | _) | ⟨j, l, d, p, y⟩)
  case inr =>
    dsimp only; split
    · exact .map _ (cheap_first ..)
    · rw [← _root_.map_bind]
      exact .map _ (cheap_seal c _ _ _ _ _ (by cases t.2.2 (p, y); exacts [.inl rfl, .inr ⟨_, rfl⟩]))
  case inl.pass.inl.inl.inr.inl => exact .map _ (cheap_points z (by dsimp only; cases t.2.2 (z.1, z.2); exacts [.inl rfl, .inr ⟨_, rfl⟩]))
  all_goals exact .map _ (cheap_call _)
omit h k

omit [Inhabited C] [AddCommGroup Sh] in
theorem reduction_right [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] {D : Teller (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F (Pub S F) V Prop} {o} 
    (c : Law.Calls o D n) (ho : ∀ x, o (.pass (.inl (.inr x))) = true ∧ o (.label x) = true := by exact fun _ => ⟨rfl, rfl⟩) :
    Law.Calls Sum.isRight (reduction D) (n + 1) := by
  rw [reduction_eq]
  refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ [] c)⟩
  rintro (((((c | c) | c) | x) | c) | _ | x) T n <;> simp only [host, row] <;> (try split) <;>
    simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind, ho]
omit [Inhabited C] [AddCommGroup Sh] in
theorem reduction_left [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] {D : Teller (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F (Pub S F) V Prop}
    (c : Law.Calls (· matches .pass _) D n) : Law.Calls Sum.isLeft (reduction D) n := by
  rw [reduction_eq]
  refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ [] c)⟩
  rintro (((((c | c) | c) | x) | c) | _ | x) T n <;> simp only [host, row] <;> (try split) <;>
    simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
def ind (f x : Family) : ℕ := (decide (x = f)).toNat
variable (Z) in
def tellW (f : Family) : Tell (Ora S F C P ⊕ Arg X S F Sd) (Arg X S F Sd) → ℕ
  | .pass x => ind f (family (Z := Z) (.inl x)) | .pub => 0 | .label _ => ind f .args
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] {Γ : System (c.rel (S := S)) V P K} {g np nv ns : ℕ} {f : Family}
theorem cost_keys (j) : Costs (fun x => tellW (X := X) (Sd := Sd) Z f (.pass (.inl x))) ((labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E).keygen j) (2 * ind f .keys) ∧
    Costs (fun x => tellW (X := X) (Sd := Sd) Z f (.pass (.inl x))) ((labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E).fake j) (2 * ind f .keys) :=
  ⟨fun _ _ _ _ => ⟨by simp [tellW, family]; omega, fun _ => ⟨by simp [tellW, family]; omega, fun _ => trivial⟩⟩,
    fun _ _ => ⟨by simp [tellW, family]; omega, fun _ _ _ => ⟨by simp [tellW, family]; omega, fun _ => trivial⟩⟩⟩
variable {B : Below X Key S F Sh C P Sd V N Prop} (law : Γ.Lawful g np nv ns)
  (hB : Fine (ind f) (2 * ind f .keys) (ind f .args) (ind f .proofs * max np ns) n B)
include hB
theorem Fine.back : Costs (backWeight (tellW Z f) (ind f .proofs) (ind f .proofs * max np ns) (2 * ind f .keys) 0) B n :=
  hB.1.mono (fun x => by rcases x with (_ | _) | _ | _ | _ | _ <;> simp [backWeight, backW, tellW, family]) le_rfl
include law
theorem Fine.late {Y} {RY : Y → Type} :
    Costs (Sum.elim (fun x => ind f (family x)) fun _ => 0) (left (R' := RY) ((labelling c.E).allIdeal Γ B)) n :=
  (allIdeal_begun _ law (cost_keys c) hB.back hB.2).via fun x => by rcases x with x | x <;> exact .call le_rfl
theorem Fine.tell (read test t) : Costs (tellWeight (tellW Z f) (ind f .proofs)) ((labelling c.E).teller Γ read Says.pubs false test t B) n :=
  .map _ (trial_begun _ law (cost_keys c) false t hB.back hB.2)
omit hB law

theorem hiddenCounts : HiddenCounts := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ _ _ V N _ c Γ read dig le cutA cut first hidden b g np nv ns a u l s q A law hA hC h T n all
  have run o wp wl wq ws : Costs _ T _ :=
    cost_run c dig le cutA cut first hidden (b := b) (o := o) (wp := wp) (wl := wl) (wq := wq) (ws := ws) hA hC h
  have beg : (begunM Key V).Keeps _ T [] := run_begun c dig le cutA cut first hidden (b := b) A
  clear_value T
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have seals : Law.Calls Sum.isRight T (a * N) := Costs.iff.1 ((run (fun _ => 0) 0 0 0 1).mono
    (fun x => by rcases x with (_ | _ | _ | _ | _) | _ <;> simp [midW]) (by subst hM; simp [mul_add, mul_comm, add_comm]))
  have one f : Costs (midW (ind f) (2 * ind f .keys) (ind f .args) (ind f .proofs * max np ns)
      (ind f .points + (ind f .args + ind f .args))) T (all f) :=
    (run _ _ _ _ _).le (by subst hM; cases f <;> simp [ind, all, n] <;> ring_nf <;> omega)
  refine ⟨⟨⟨Costs.iff.1 ((fine_sealed c (run (ind .proofs) 0 0 0 _) beg).1.mono (fun x => ?_) (by simp [ind])),
      Costs.iff.1 ((fine_sealed c (run (fun _ => 0) 0 0 1 _) beg).1.mono (fun x => ?_) (by simp [n]; ring_nf; rfl))⟩, seals,
      Costs.iff.1 ((Costs.iff.2 seals).mono (fun x => ?_) le_rfl), h.1, Costs.iff.1 ((Costs.iff.2 (h.2.2.2 .points)).mono (fun x => ?_) le_rfl)⟩,
    fun j f => ⟨Costs.iff.1 ?_, Costs.iff.1 ?_⟩, fun test t => ?_⟩
  · rcases x with (_ | _) | _ | _ | _ | _ <;> simp [backW, family, ind]
  · cases x <;> simp [backW]
  · rcases x with _ | ⟨_, _ | _, _ | _, _⟩ <;> simp
  · rcases x with ((((_ | _ | _) | _) | _) | _ | _ | _ | _ | _) <;> simp [family]
  · refine Costs.mono (w := Sum.elim (fun x => ind f (family x)) fun _ => 0) (n := 4 * 0 + all f) ?_ (fun x => by cases x <;> simp [ind]) (by simp)
    exact Costs.bind (.each _ fun _ => .call le_rfl) fun w => (fine_planted c (one f) beg j w).late c law
  · refine Costs.mono (w := Sum.elim (fun x => ind f (family x)) fun _ => 0) (n := (List.replicate j ()).length * 0 + all f) ?_ (fun x => by cases x <;> simp [ind]) (by simp)
    exact Costs.bind (.mapM _ fun _ => .call le_rfl) fun w => (fine_plantedAll c (one f) beg w).late c law
  have tell f := (fine_sealed c (one f) beg).tell c law read test t
  intro D
  have args : Law.Calls (fun | .pass (.inl (.inr _)) | .label _ => true | _ => false) D (all .args) :=
    Costs.iff.1 ((tell .args).mono (fun x => by rcases x with ((_ | _) | _) | _ | _ <;> simp [tellWeight, tellW, ind, family]) le_rfl)
  refine ⟨fun f => Costs.iff.1 ((tell f).mono (fun x => ?_) le_rfl), args, reduction_right args, reduction_left (Costs.iff.1
    ((((((tell .keys).add (tell .points)).add (tell .challenges)).add (tell .args)).add (tell .proofs)).mono (fun x => ?_) le_rfl))⟩
  · rcases x with (_ | _) | _ | _ <;> simp [tellWeight, tellW, ind, family, eq_comm]
  · rcases x with (((_ | _ | _) | _) | _) | _ | _ <;> simp [tellWeight, tellW, ind, family]
end Vrf.Transparency.Anchored
