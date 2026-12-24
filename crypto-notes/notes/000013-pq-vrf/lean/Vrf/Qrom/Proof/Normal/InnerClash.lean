import Vrf.Qrom.Proof.Normal.InnerTarget
/-! # Part (e): collisions of the inner hash -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q X K In Aux Out Proof Leak SK α : Type} {R : Q → Type} {n r : ℕ}

/-- The challenger on hashed inputs, where O holds the hashes. -/
def Rules.through (ρ : Rules n In Aux Out Proof Leak SK) (O : X → Fin n → In) : Rules n X Aux Out Proof Leak SK :=
  { ρ with val := fun i k x => ρ.val i k (O x i), prove := fun i k x a => ρ.prove i k (O x i) a }
/-- The calls that may be made in superposition. -/
def quiet : Q ⊕ Ask n In Aux Out → Bool | .inl _ | .inr (.peek _) => true | _ => false
theorem grows (ρ : Rules n In Aux Out Proof Leak SK) (g : (x : Q) → R x) {p : Prog _ (Two R (Handed Out Proof Leak SK)) α} {h : ℕ}
    (hp : Law.Calls (!quiet ·) p h) (k : Fin n → K × SK) : ∀ y ∈ (lawWith (ρ.host g) p (opening k)).support, y.2.2.2.length ≤ h := by
  intro y hy
  have l (b : Bool) (c) (l : Marks n In) : ((note b c l).length : ℕ∞) ≤ l.length + (1 * true.toNat : ℕ) := by cases b <;> simp [note]
  have := lawWith_grows (μ := fun s : Desk n In SK => s.2.2.length) (k := 1) (fun c s => ?_) hp _ y hy
  · simpa [opening] using this
  rcases c with x | e | (⟨i, x, a⟩ | i) | (p | e) | c <;> try exact p.elim
  all_goals simp only [Rules.host, Rules.answer, PMF.mem_support_pure_iff, PMF.mem_support_map_iff]
  · rintro _ rfl; exact le_self_add
  · rintro _ rfl; exact l true ..
  · rintro _ ⟨_, -, rfl⟩; exact l ..
  · rintro _ rfl; exact l ..
  · rintro _ rfl; exact le_self_add
  · rintro _ rfl; exact le_self_add
theorem calls_shadow {S : Regs} {t : Tree S Q R α} {w o : Q → Bool} {q d h} (u : t.Caps w (Law.Plain o · 1) q d h) (hw : ∀ x, ¬ o x → w x) (ψ) :
    Law.Calls (!o ·) (t.shadow ψ) h := by
  have none {β : Type} (f : Prog Q R β) (j) (v : Law.Plain o f j) : Law.Calls (!o ·) f 0 := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact v.elim
    | ask x k ih => exact ⟨by simp [v.1], fun y => by simpa using ih y _ (v.2.2 y)⟩
  induction t generalizing q d h ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) ψ
  | ask x k ih =>
    have : (!o x).toNat ≤ (w x).toNat := by have := hw x; cases _ : o x <;> simp_all
    exact ⟨this.trans u.1, fun y => Law.calls_mono (ih y (u.2 y) ψ) (Nat.sub_le_sub_left this _)⟩
  | act m op k ih => exact fun i _ => ih i (u.2 i) _
  | layer l f k ih =>
    exact Hop.calls_le (Forced.calls_map _ _ _ _ (Hop.calls_each fun _ => none _ _ (u.1 _))) (fun _ => ih u.2.2.2 _) (by simp)
/-- The points of the guess and of the first h marks. -/
def points (k : Fin n → K) (h : ℕ) (a : Option ((Fin n × X) × Out)) (l : Marks n X) : List (K × X) :=
  (a.map fun e => (k e.1.1, e.1.2)).toList ++ (l.take h).filterMap fun m => m.2.map (k m.1, ·)
def clashes (l : List (K × X)) : Prog (K × X) (fun _ => In) Prop := (¬ Hop.Apart (fun _ y => y) ·) <$> Hop.reads l
theorem calls_reads (l : List (K × X)) : NoDraw (Hop.reads (V := fun _ => In) l) ∧ Law.Calls all (Hop.reads (V := fun _ => In) l) l.length := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons z l ih => exact ⟨fun _ => Hop.noDraw_map _ ih.1, by simp, fun _ => Forced.calls_map _ _ _ _ ih.2⟩
theorem fixed_clashes (H : K × X → In) (l : List (K × X)) : fixed H (clashes l) = .pure (∃ z ∈ l, ∃ z' ∈ l, H z = H z' ∧ z ≠ z') := by
  rw [clashes, fixed_map, Hop.fixed_eval _ (calls_reads l).1, Hop.eval_reads, PMF.pure_map]
  simp [Hop.Apart]
variable {S : Scheme Q R} [Fintype S.In] [Nonempty S.In] [Fintype X] {plain : ∀ pk k u, NoDraw (S.eval pk k u)} {corrupt asked : Bool}
theorem plain_inner (X : Type) (plain : ∀ pk k u, NoDraw (S.eval pk k u)) : ∀ pk k u, NoDraw ((inner S X).eval pk k u) := fun pk k _ _ => Hop.noDraw_via (plain pk k _) fun _ _ => trivial
variable (X n plain corrupt asked) in
abbrev Hashed := Sys n (plain_inner X plain) corrupt asked
theorem rules_inner (g : (x : Q) → R x) (H : S.PK × X → S.In) (pk : Fin n → S.PK) :
    rules (inner S X) corrupt asked (Math.join g H) pk = (rules S corrupt asked g pk).through fun x i => H (pk i, x) := by
  simp only [rules, Rules.through]
  congr 1 <;> funext i k x
  · exact Hop.eval_via ..
  · funext a; exact fixed_left ..
/-- The run on hashed inputs from the keys k. -/
def hashedRun (A : (Hashed X n plain corrupt asked).Player α) (k : Fin n → S.PK × S.SK) :=
  (A fun i => (k i).1).serve (Hashed X n plain corrupt asked).host (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), [])
theorem collide {A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Hashed X n plain corrupt asked).Reply) (Option ((Fin n × X) × S.Out))} {q d h}
    (hA : A.Meets reading (Law.Plain quiet · 1) q d h) (g : (x : Q) → R x) (k : Fin n → S.PK × S.SK) :
    (Env.random fun _ => unif S.In).Pr ((hashedRun A.shadow k).via (Math.fill g) >>= fun y =>
      clashes (points (fun i => (k i).1) h y.1 (desk y.2).2.2)) ≤ Quantum.collisionBound (q + h) (d + h) (h + 1) (1 / Fintype.card S.In) := by
  let c : Code _ (Two (Hash R (S.PK × X) S.In) (Hashed X n plain corrupt asked).Reply) (Option ((Fin n × X) × S.Out)) Unit (fun _ : S.PK × X => S.In) _ :=
    ⟨_, fun _ => pure (fun i => (k i).1, (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), [])),
      fun x s => ((Hashed X n plain corrupt asked).host x s).via (Math.fill g), fun a s => pure (a, s)⟩
  have pw : Law.Pointwise quiet all 1 c.host := by
    rintro ((x | z) | e | a | (p | e) | b) s hx
    exacts [⟨pure _, trivial, rfl⟩, ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, (nomatch hx), (nomatch hx), p.elim,
      ⟨_, by simp only [via_map, via_bind, left_fill, via_noDraw g (plain ..)]; exact ⟨rfl, one_pos, fun _ => trivial⟩, via_map ..⟩,
      ⟨_, by simp only [scheme.valued, via_map, via_bind, left_fill, via_noDraw g (plain ..)]; exact ⟨rfl, one_pos, fun _ => trivial⟩, via_map ..⟩]
  have zero {β : Type} (p : Prog Q R β) : Law.Calls all (p.via fun x => (pure (g x) : Prog (S.PK × X) (fun _ => S.In) _)) 0 :=
    Hop.calls_via (k := 0) (Prog.Calls.none p 0).law fun _ => trivial
  have caps := inside_caps hA (c := c) pw (fun _ => trivial) (by
    rintro ((x | z) | e | (⟨i, x, a⟩ | i) | (p | e) | b) s
    all_goals first | exact p.elim | exact ⟨le_rfl, fun _ => trivial⟩ | trivial | skip
    all_goals
      simp only [c, System.host, scheme.valued, via_map, via_bind, left_fill]
      repeat refine Forced.calls_map _ _ _ _ ?_
      exact ⟨le_rfl, fun _ => zero _⟩) fun _ _ => trivial
  have same := inside_same hA (c := c) (fun x s hx => (pw x s hx).imp fun _ => And.right) ()
  have e : c.run A.shadow () = (hashedRun A.shadow k).via (Math.fill g) := (bind_pure _).trans (via_serve ..).symm
  rw [← e, (same.left _).pr]
  refine (Forced.collide (watch := all) (n := h + 1) ((Hop.meets ..).2 _ _ _ _ caps) (fun y => Forced.calls_map _ _ _ _ (Law.calls_mono (calls_reads _).2 ?_))
    (fun _ y => y) (γ := 1 / Fintype.card S.In) (by positivity) (fun z z' y _ _ _ => ?_) fun t y u hu => ?_).trans_eq ?_
  · rw [points, List.length_append, add_comm]
    exact add_le_add ((List.length_filterMap_le ..).trans (List.length_take_le ..)) Option.length_toList_le
  · rw [← mean_ind, mean_ind_eq, unif_apply]; simp [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos : (0 : ℝ) < Fintype.card S.In)]
  · simp only [Forced.logged, serve_map, fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have := (fixed_leaves t (Hop.Rule.leaves_reads all _ (fun _ _ => rfl) []) v hv).1
    exact fun h h' => h fun a ha b hb => h' a (this a ha) b (this b hb)
  · simp only [Gains.quantum, Quantum.collisionBound]; norm_num
end Vrf.Qrom.Normal.Rows
