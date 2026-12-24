import Validator.FirmFiles
import Authority.AuthorityProofs.Fair
/-! Late, for any V and node, from Replay and Draw. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator.LateRecords
open TapeTheorems ByteValidator.Core
variable {α β γ : Type} {U : ℕ}
theorem play_then {D : Req U → (List Str → Q γ) → Q γ} {f : α → Pg U β} {e} : ∀ B : Pg U α, (B.then f).play D e = B.play D fun a => (f a).play D e
  | .out _ => rfl
  | .ask _ k | .press _ k => congrArg _ (funext fun a => play_then (k a))
theorem tries_then {f : α → β} : ∀ (B : Pg 0 α) M, B.Tries M → (B.then fun a => .out (f a)).Tries M
  | .out _, _, _ => trivial
  | .ask _ k, _, ⟨M, x, y⟩ => ⟨M, x, fun a => tries_then (k a) M (y a)⟩
  | .press q _, _, _ => q.u.elim0
theorem raw_map (φ : α → β) : ∀ (l : List Ans) (t : Q α) g ms, let s := l.foldl Ms.raw ⟨t, g, ms⟩
    l.foldl Ms.raw ⟨t.bind fun o => .done (φ o), g, ms⟩ = ⟨s.t.bind fun o => .done (φ o), s.g, s.ms⟩
  | [], _, _, _ => rfl
  | _ :: l, .done x, _, _ => raw_map φ l (.done x) _ _
  | _ :: l, .ask _ _ k, _, _ => raw_map φ l (k _) _ _
theorem raw_done {x : α} : ∀ (l : List Ans) g ms, (l.foldl Ms.raw ⟨.done x, g, ms⟩).t = .done x
  | [], _, _ => rfl
  | _ :: l, _, _ => raw_done l _ _
/-- A first part that does not read ρ. -/
theorem part_le {Ω : Type} [Fintype Ω] (μ : Law Ω) {A : α → Prop} {x : ℝ} (h0 : 0 ≤ x) (t : Q β) (f : Ω → β → Q α) (g ms) (l : List Ans)
    (h : ∀ y g ms (l : List Ans), μ.P (fun ρ => ∃ o ∈ (l.foldl Ms.raw ⟨f ρ y, g, ms⟩).t.out, A o) ≤ x) :
    μ.P (fun ρ => ∃ o ∈ (l.foldl Ms.raw ⟨t.bind (f ρ), g, ms⟩).t.out, A o) ≤ x := by
  have := fun ρ => t.part_eq (f ρ) g ms l
  cases u : t.part g ms l <;> simp only [u, Option.elim] at this
  · exact Law.E_le _ fun ρ => (ind_neg fun ⟨_, e, _⟩ => nomatch e.symm.trans (this ρ)).trans_le h0
  · simp only [this]; exact h ..
theorem swap_le {A B : Type} {_ : Fintype A} {_ : Fintype B} {μ : Law A} (ν : Law B) {x : ℝ} {F G : A → B → ℝ} (h : ∀ b, μ.E (F · b) ≤ x + μ.E (G · b)) :
    μ.E (fun a => ν.E (F a)) ≤ x + μ.E fun a => ν.E (G a) := by
  rw [Law.E_comm, μ.E_comm ν G, ← ν.E_const x, ← Law.E_add]; exact Law.E_mono _ h
theorem after_snoc (n : Node) (δ g) (m : Moves) (o) : n.after δ g (m ++ [o]) = (n.after δ g m).bind fun s => n δ (ghost m).c (ghost m).fl g s o := by
  have k : ∀ (f f' : List Str → _ → Option (List Str)) (l : List ((Act × Coin) × ℕ)), (∀ s, ∀ x ∈ l, f s x = f' s x) → ∀ s, l.foldlM f s = l.foldlM f' s := fun f f' l =>
    l.rec (fun _ _ => rfl) fun a l ih h s => by
      rw [List.foldlM_cons, List.foldlM_cons, h s a (.head _), funext (ih fun s x m => h s x (.tail _ m))]
  rw [Node.after, List.zipIdx_append, List.foldlM_append, k _ _ _ fun s x e => by
    show (let y := ghost ((m ++ [o]).take x.2); n δ y.c y.fl g s x.1) = let y := ghost (m.take x.2); n δ y.c y.fl g s x.1
    rw [List.take_append_of_le_length (by simpa using (List.snd_lt_of_mem_zipIdx e).le)]]
  simp [Node.after]
variable (W : Warden) (ι : List ByteArray → W.Files)
abbrev Fm (y : Ghost) : Prop := Firm W y.c (ι y.fl)
def B (y : Ghost) (r : Coin) : Prop := (∃ g bs, W.run y.c (ι y.fl) r g bs ≠ none) ∧ ¬ Fm W ι y
/-- Some move leaves firm files for others that pass on its coins. -/
def Bad : Ghost → Moves → Prop
  | _, [] => False
  | y, o :: l => Fm W ι y ∧ B W ι (y.next o.1) o.2 ∨ Bad (y.next o.1) l
variable {W ι}
theorem bad_app {b} : ∀ {a : Moves} {y}, Bad W ι y (a ++ b) ↔ Bad W ι y a ∨ Bad W ι (a.foldl (·.next ·.1) y) b
  | [], _ => (false_or _).symm.to_iff
  | _ :: _, _ => (or_congr_right bad_app).trans or_assoc.symm
theorem bad_go {r} : ∀ (l : List (ℕ × List Str)) y, ¬ Bad W ι y (l.map fun z => (.go z.1 z.2, r))
  | [], _ => id
  | _ :: l, _ => (·.elim (fun h => h.2.2 h.1) (bad_go l _))
theorem taken {n δ g} (R : Replay W n ι δ) (h0 : Fm W ι (ghost [])) (m : Moves) : n.after δ g m ≠ none → ¬ Bad W ι (ghost []) m →
    (∀ i, Fm W ι (ghost (m.take i))) ∧ (m ≠ [] → ∀ r, W.run (ghost m).c (ι (ghost m).fl) r g (ghost m).bs ≠ none) := by
  induction m using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨fun _ => by rwa [List.take_nil], (· rfl |>.elim)⟩
  | append_singleton m o ih =>
    intro a b
    have p : n.after δ g m ≠ none := fun e => a (by rw [after_snoc, e]; rfl)
    have f := (ih p fun x => b (bad_app.2 (.inl x))).1
    have v := ((R g m o p f _ (.inl rfl)).1 a).2
    have e : ghost (m ++ [o]) = (ghost m).next o.1 := List.foldl_concat ..
    have u : Fm W ι (ghost (m ++ [o])) := by_contra fun x => b (bad_app.2 (.inr (.inl ⟨(congrArg (Fm W ι <| ghost ·) List.take_length).mp (f _), ⟨_, _, e ▸ v⟩, e ▸ x⟩)))
    refine ⟨fun i => ?_, fun _ r => u o.2 r ▸ v⟩
    rcases le_or_gt i m.length with l | l
    exacts [List.take_append_of_le_length l ▸ f i, by rwa [List.take_of_length_le (by simpa)]]
theorem draws (d : Draw W) {S} {D : ∀ {α}, Req U → (List Str → Q α) → Q α} (b : ∀ {α β} (f : β → Q α) q e, (D q e).bind f = D q fun y => (e y).bind f)
    (e : {m // S m} × Claims → α) (π : α → Moves) (h : ∀ y, π (e y) = y.1) : ∀ L m (x : Life U S L m) g ms (l : List Ans), (Core.U (Fin L → Coin)).P (fun ρ =>
    ∃ o ∈ (l.foldl Ms.raw ⟨(x.over ρ).play D fun y => .done (e y), g, ms⟩).t.out, ¬ ∃ z, π o = m ++ z ∧ ¬ Bad W ι (ghost m) z) ≤ L / 2 ^ 109
  | 0, m, x, g, ms, l => Law.E_le _ fun ρ => (ind_neg fun ⟨o, a, u⟩ => by
    cases (congrArg Q.out (raw_done l g ms)).symm.trans a; exact u ⟨[], (h _).trans m.append_nil.symm, id⟩).trans_le (by simp)
  | L + 1, m, x, g, ms, l => by
    rw [Law.P, ← E_equiv (Fin.consEquiv fun _ => Coin), E_pair]
    refine (Law.E_mono (g := fun r => ind (B W ι ((ghost m).next x.1) r) + L / 2 ^ 109) _ fun r => ?_).trans ?_
    · refine le_of_eq_of_le (Law.E_congr _ fun ρ => ?_) (part_le _ (A := fun o => ¬ ∃ z, π o = m ++ z ∧ ¬ Bad W ι (ghost m) z) (add_nonneg (ind_nonneg _) (by positivity)) ((x.2 r).play D .done)
        (fun ρ y => (y.2.2.over ρ).play D fun y => .done (e y)) g ms l fun y g ms l => ?_)
      · exact congrArg (fun t => ind (∃ o ∈ (l.foldl Ms.raw ⟨t, g, ms⟩).t.out, ¬ ∃ z, π o = m ++ z ∧ ¬ Bad W ι (ghost m) z))
          ((play_then (x.2 r)).trans (Pg.play_bind (b _) .done _).symm)
      refine (Law.P_mono _ fun ρ ⟨o, a, u⟩ => ?_).trans ((Law.P_or _ (fun _ => _) _).trans (add_le_add (Law.E_const ..).le (draws d b e π h L _ y.2.2 g ms l)))
      refine or_iff_not_imp_left.2 fun n => ⟨o, a, fun ⟨z, v, w⟩ => u ⟨_, v.trans (by rw [List.append_assoc, List.append_assoc]), fun k => ?_⟩⟩
      rw [ghost, List.foldl_append, List.foldl_append] at w
      refine (bad_app.1 k).elim (fun k => ?_) fun k => (bad_app.1 k).elim (bad_go _ _) w
      generalize y.1 = j at k
      cases j
      exacts [k, k.elim (n ·.2) (by rw [List.take_nil]; exact id)]
    · rw [Law.E_add, Law.E_const, Nat.cast_succ, add_div, add_comm]
      exact add_le_add le_rfl ((mean_eq _ inferInstance _).symm.trans_le (d ..))
attribute [local irreducible] press Law.E in
theorem _root_.ByteValidator.late_of {n δ} (R : Replay W n ι δ) (d : Draw W) (h0 : Firm W default (ι [])) : Late W n ι δ := fun U L T N Z D => by
  intro X E
  refine ⟨?_, fun M ρ h => tries_then _ _ (tries_then _ _ h)⟩
  let V := (W.live n ι δ).1
  let φ : Out V → Out W.1 := fun o => ⟨o.c, ι (ghost o.files).fl, o.bs, o.N⟩
  have b := fun (k : World.Keys U) σ h α β f q e => show (World.dv 0 W k σ h q e : Q β).bind f = (World.dv 0 W k σ h q fun y => (e y).bind f : Q α) from press_bind ..
  have b0 := fun α β (f : β → Q α) => @Pg.play_bind _ 0 _ _ (·.u.elim0) (·.u.elim0) f (·.u.elim0) (B := Z)
  let Y := Σ h, Life U (fun m => W.hm (ι (ghost m).fl) = h) L []
  let t := fun k σ => Q.ask [] none fun _ => Z.play (·.u.elim0) fun z => (z.2 (World.Yn 0 k)).play (World.dv 0 W k σ z.1) fun x => Q.done (⟨z.1, x⟩ : Y)
  let f := fun k σ ρ (y : Y) => (y.2.over ρ).play (World.dv 0 W k σ y.1) fun z => .done (⟨(ghost z.1).c, z.1, (ghost z.1).bs, z.2⟩ : Out V)
  have e1 : ∀ ρ r k σ, ((X ρ).play 0 r k σ).t = (t k σ).bind (f k σ ρ) := fun ρ r k σ => congrArg (Q.ask [] none) (funext fun _ => by
    simp only [X, World.rest, b0, play_then, Pg.play, Pg.play_bind (b k σ _ _ _ _), Q.bind]; rfl)
  have e2 : ∀ ρ r k σ, ((X ρ).again.play 0 r k σ).t = ((X ρ).play 0 r k σ).t.bind fun o => .done (φ o) := fun ρ r k σ => by
    rw [e1]
    refine congrArg (Q.ask [] none) (funext fun _ => ?_)
    simp only [X, f, World.again, World.rest, b0, play_then, Pg.play, Pg.play_bind (b k σ _ _ _ _), Q.bind]; rfl
  rw [mean_eq _ inferInstance, mean_eq _ inferInstance]
  refine (Law.E_congr _ fun ρ => (X ρ).pr_eq 0 _).trans_le (le_of_le_of_eq ?_ (congrArg (_ + ·) (Law.E_congr _ fun ρ => (X ρ).again.pr_eq 0 _).symm))
  unfold Law.P
  refine swap_le _ fun r => swap_le _ fun k => swap_le _ fun σ => swap_le (Core.U (Tape T)) fun ω => ?_
  refine (Law.P_mono _ fun ρ ⟨o, _, a, u⟩ => ?_).trans ((Law.P_or ..).trans (add_le_add (part_le _ (by positivity) (t k σ) (f k σ) (fun _ => none) [] (.ofFn ω)
    fun y => draws (ι := ι) d (fun {α β} => b k σ y.1 α β) _ (fun o : Out V => o.files) (fun _ => by rfl) L _ y.2) le_rfl))
  obtain ⟨a, v⟩ := (Play.ends_iff _ ω).1 a
  obtain ⟨⟨p, q, s, w⟩, -⟩ := Option.ite_none_right_eq_some.1 v
  have z : ((X ρ).again.play 0 r k σ).fin (.ofFn ω) = _ := (congrArg (fun t => (List.ofFn ω).foldl Ms.raw (Q.init t)) (e2 ..)).trans (raw_map φ ..)
  refine or_iff_not_imp_left.2 fun x => ?_
  obtain ⟨R, y⟩ := Option.ne_none_iff_exists'.1 ((taken R h0 _ w fun y => x ⟨o, e1 ρ r k σ ▸ a, fun ⟨_, i, j⟩ => j (by cases i; exact y)⟩).2 s r)
  refine ⟨φ o, R, (Play.ends_iff _ ω).2 ?_, ?_⟩
  · rw [z, ← p, ← q] at *
    refine ⟨?_, y⟩
    show ((((X ρ).play 0 r k σ).fin (.ofFn ω)).t.bind _).out = _
    revert a; generalize (Play.fin _ _).t = j; cases j <;> rintro ⟨⟩; rfl
  · refine (congrArg _ (funext fun n => ?_)).mp u
    have mk : ∀ V (P : Play V U), P.Marks (P.eff ω) n ↔ ∃ p, (p, n) ∈ (P.fin (.ofFn ω)).ms := fun _ P => by rw [Play.marks_iff, Play.ofFn_eff, Play.st_eff]
    exact propext ((mk ..).trans (.trans (by rw [z]; rfl) (mk ..).symm))
end ByteValidator.LateRecords
#print axioms ByteValidator.late_of
