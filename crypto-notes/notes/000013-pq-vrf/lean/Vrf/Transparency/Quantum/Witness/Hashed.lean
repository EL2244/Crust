import Vrf.Transparency.Quantum.Proof.HashedMore
import Vrf.Transparency.Witness.Systems
/-! Witnesses, controls and pins for the systems on hashed trees. -/
noncomputable section
namespace Vrf.Transparency.Post.Trees
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Nets
open Common.Prog (Same)
variable {G S W Z P K I : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}

/-- Witness: for the Ascon and AES directories with lookups of three labels and shards of `2^18` rows, all premises of both forms hold. -/
theorem premises (S X : Type) [Fintype S] [Nonempty S] (long) (P : Block.Padding X Block) (c t o) :
    (∃ b, let F := covering (padded 8 9 106 c t) b; let J := (asconRotation F.G.K S long).jobs (ν := 18) o 3
      Covered F ∧ (asconKeys F.G.K S long).Exact (F.dm + 1) ∧ (∀ i, Finite (J i).A.St ∧ (J i).z.steps.length ≤ 1058) ∧
      Nonempty ((i : _) → Writes F (((J i).live F).lists _))) ∧
    ∃ b, let F := covering (padded 14 10 109 c t) b; let J := (aesRotate F.G.K S P).jobs (ν := 18) o 3
      Covered F ∧ (Aes.keys F.G.K S P).Exact (F.dm + 1) ∧ (∀ i, Finite (J i).A.St) ∧
      Nonempty ((i : _) → Writes F (((J i).live F).lists _)) := by
  have f := jobsFinite (padded 8 9 106 c t).G.K S X long P 18 18 3 o o
  obtain ⟨a, ha⟩ := written (padded 8 9 106 c t) _ _ _ _ _ _ _ _ _ f.1
  obtain ⟨b, hb⟩ := written (padded 14 10 109 c t) _ _ _ _ _ _ _ _ _ f.2.1
  exact ⟨⟨max a 256, (coveredAt c t _ (le_max_right ..)).1, (asconExact ..).1, fun i => ⟨f.1 i, (asconRounds _ S long 18 18 3 o o).1 i⟩,
    ha _ (le_max_left ..)⟩, max b 256, (coveredAt c t _ (le_max_right ..)).2.1, Aes.exact .., f.2.1, hb _ (le_max_left ..)⟩

/-- One request and no query: accept if the proof meets `f`. -/
def looks (s : S) (f : P → Prop) : Asker RG V S Unit P Prop := (fun π => ∃ p ∈ π, f p) <$> call (Ask.prove s ())
theorem looks_plays (s : S) (f : P → Prop) : Vole.Plays 1 0 0 0 1 (looks (RG := RG) (V := V) s f) :=
  have c := Qrom.counting.2.1 _ _ _ (looks (RG := RG) (V := V) s f) Shapes.asked Shapes.hashed
  Shapes.plays_iff.2 ⟨(c.2 0 0 0 0 (c.1 0 ⟨le_rfl, fun _ => trivial⟩)).1 1 0 0 0 (Nat.zero_le _) le_rfl le_rfl le_rfl, le_rfl, fun _ => trivial⟩
/-- Control: if a proof shows which of two witnesses made it, no simulator serves both. -/
theorem shows (Γ : System rel V P K) (T : Tester S W P V) (E : Env _ (Two RG V)) (s w w') (f : P → Prop)
    (h : Leaves (fun π => ∃ p ∈ π, f p) (Γ.prove s w)) (h' : Leaves (fun π => ¬ ∃ p ∈ π, f p) (Γ.prove s w')) :
    1 ≤ gap Γ T E (fun _ => some w) (looks s f) + gap Γ T E (fun _ => some w') (looks s f) := by
  have a : E.Pr ((looks s f).via (proving Γ fun _ => some w)) = 1 := by
    rw [looks, via_map, via_call]; exact pr_one _ (leaves_map_iff.2 (leaves_own h))
  have b : E.Pr ((looks s f).via (proving Γ fun _ => some w')) = 0 := by
    rw [looks, via_map, via_call]; exact pr_zero _ (leaves_map_iff.2 (leaves_own h'))
  have c : (looks s f).serve (T.host (RG := RG) fun _ => some w) (T.start, []) = (looks s f).serve (T.host fun _ => some w') (T.start, []) := by
    rw [looks, serve_map, serve_map, serve_call, serve_call]; rfl
  rw [gap, gap, a, b, c]
  linarith [le_abs_self (1 - E.Pr (Prod.fst <$> (looks s f).serve (T.host fun _ => some w') (T.start, []))),
    neg_le_abs (0 - E.Pr (Prod.fst <$> (looks s f).serve (T.host fun _ => some w') (T.start, [])))]
/-- A prover that prints its witness. -/
def printing (V : Z → Type) : System (fun (_ : Unit) (_ : Bool) => True) V Bool Unit where
  prove _ w := pure (some w)
  verify _ _ := pure true
  once := False
  σ := Unit
  start := ()
  set _ _ := none
  simulate _ u := pure (none, u)
  secret _ := ()
  guess _ _ := []
  extract _ _ := some
/-- Control: it does not hide, whatever the simulator. -/
theorem printing_loses (T : Tester Unit Bool Bool V) (E₀ : Env Z V) : ¬ Hides (printing V) T E₀ false fun _ _ _ _ => 1 / 3 := fun H => by
  have one (w) := H Empty (fun _ => Unit) (.fixed nofun) (fun _ => some w) (looks () (· = true)) 0 0 0 1 (Math.steady_fixed _)
    (fun _ _ _ => trivial) (looks_plays ..)
  have := shows (printing V) T (Core.beside (.fixed (R := fun _ : Empty => Unit) nofun) E₀) () true false (· = true) ⟨_, rfl, rfl⟩ (fun ⟨_, a, b⟩ => by cases a; cases b)
  exact absurd (this.trans (add_le_add (one true) (one false))) (by norm_num)
section
variable {Sh : Shape} {R : Rel Sh.K Sh.Wit Sh.Pad} {O : Ops R Z V} {F : Faker O} (B : Blank R W) (T : O.Tells F)
/-- Control: a prover that always sends the salt `r` is told from the simulator, which draws its salt. -/
theorem same_salt [Fintype O.Sent] [Nonempty O.Sent] (fresh : O.nonce = sample (unif O.Sent)) {rel : R.St → W → Prop}
    (Γ : System rel V (Proof O) K) (once) (E : Env _ (Two RG V)) (s w r) (h : Leaves (fun π => ∃ p ∈ π, p.sent = r) (Γ.prove s w)) :
    1 - 1 / card O.Sent ≤ gap Γ (B.tester T once) E (fun _ => some w) (looks s (·.sent = r)) := by
  have a : E.Pr ((looks s (·.sent = r)).via (proving Γ fun _ => some w)) = 1 := by
    rw [looks, via_map, via_call]; exact pr_one _ (leaves_map_iff.2 (leaves_own h))
  refine le_trans (sub_le_sub a.ge ?_) (le_abs_self _)
  have b : E.Pr (sample (unif O.Sent) >>= fun x => pure (x = r)) = 1 / card O.Sent := by
    rw [Env.Pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_pure, mean_pure]
    rw [mean_ind_eq, unif_apply]; simp
  refine le_trans ?_ b.le
  rw [looks, serve_map, serve_call]
  simp only [Tester.host, Blank.tester, Option.isSome_some, if_true, List.find?_nil, own, via_map, Functor.map_map, Ops.keep, fresh,
    via_bind, via_sample, _root_.map_bind]
  refine Prog.Below.pr (.right _ fun x => ?_) E
  by_cases e : x = r
  · exact fun _ _ _ => (mean_ind_le_one ..).trans (by rw [lawWith_pure, mean_pure, ind_pos e])
  refine below_of_not ?_ _
  refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun plan _ => ?_
  refine leaves_map_iff.2 (leaves_via ?_ _)
  rcases F.found plan with _ | ⟨i, c⟩
  · exact nofun
  iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  refine Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
  cases y
  · exact nofun
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ ⟨p, hp, k⟩ => by cases hp; exact e k
/-- Pin: a wrong guess gets only what the proof of work installed, and nothing is set or guessed at the start. -/
theorem wrong_guess (once l z b) : (B.tester T once).set l false z = (l.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z) ∧
    (B.tester T once).set [] b z = none ∧ (B.tester T once).guess [] z = none :=
  ⟨Option.or_none, by cases b <;> rfl, rfl⟩
/-- Pin: a query that spells a witness is a guess at it, and if it is right the answer is the hidden one at shifted pads. -/
theorem right_guess (once) (m : O.Kept F) (z w) (h : T.guess m z = some (Sh.cut (B.str m.x.1 w)))
    (r : B.read m.x.1 (Sh.cut (B.str m.x.1 w)) = some w) (i : F.install m.plan m.v.h z = none) :
    (B.tester T once).guess [(m.x.1, some m)] z = some (m.x.1, w) ∧
    (B.tester T once).set [(m.x.1, some m)] true z = T.tell (B.unshift m w) (B.str m.x.1 w) z := by
  simp [Blank.tester, Blank.target, h, r, i, Option.filter_some]
end
section
variable {F : Whole} {T R J Wi Wit : Type} [Fintype T] [Fintype Wi] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J Wi z} (U : L.Use Wit)
/-- Pin: both forms draw the salt, as the control needs. -/
theorem salt_drawn (e : Writes F L) : (wrap F L).ops.nonce = sample (unif F.z.Sent) ∧ ((wrap F L).running e).nonce = sample (unif F.z.Sent) :=
  ⟨rfl, rfl⟩
/-- Control: messages with no pads meet the premise under no shift. -/
theorem unpadded (t : z.Step) (h : 0 < t.size) (δ) {s w} (r : U.rel s w) :
    ¬ Blank.Ok (S := (wrap F L).S) (R := L.rel) { blank U with say := fun s w => ((), fun _ => ((blank U).say s w).2 0), shift := δ } U.rel := fun ok => by
  let l : List F.G.K := .replicate (z.steps.idxOf t + 1) 0
  have k (u) := (ok s w r).2.2 u l l (List.suffix_refl _) (List.cons_ne_nil _ _)
  have := congrFun ((k 0).symm.trans (k 1)) 0
  have e : z.steps[l.length - 1]? = some t := by simpa [l] using List.getElem?_idxOf (z.count.2.2.2.2 t)
  change (z.steps[l.length - 1]?).elim (0 : Fin 2 → F.G.K) (pads _) 0 = (z.steps[l.length - 1]?).elim (0 : Fin 2 → F.G.K) (pads _) 0 at this
  simp [e, pads, h] at this
end
/-- Pin: a statement of no listed shape, such as one whose honest string could be zero, gets no proof in either world and is
never accepted. A listed one gets the proof, the check and the simulator of its shape. -/
theorem refusals (A : I → Piece rel) (T : Testers A) (s : S) :
    ((¬ ∃ i t, (A i).claim t = s) → (∀ w, (joined A).prove s w = pure none) ∧ (∀ π, (joined A).verify s π = pure false) ∧
      ∀ u, Prod.fst <$> (joinedTester A T).simulate s u = pure none) ∧
    ((∃ i t, (A i).claim t = s) → ∃ i t, (A i).claim t = s ∧ let up {α} := (part (fun o => (orIdle A o).V) (some i)).up (α := α)
      (∀ w, (joined A).prove s w = Option.map (Sigma.mk (β := fun o => (orIdle A o).P) (some i)) <$> up ((A i).Γ.prove t ((A i).turn t w))) ∧
      (∀ π, (joined A).verify s ⟨some i, π⟩ = up ((A i).Γ.verify t π)) ∧
      ∀ u, Prod.fst <$> (joinedTester A T).simulate s u = (·.1.map (Sigma.mk (β := fun o => (orIdle A o).P) (some i))) <$> up ((T i).simulate t (u (some i)))) := by
  simp only [joined, System.comap, System.pi, toParts, pick_self, Option.elim_some, joinedTester, Testers.pi, turnAt, Functor.map_map]
  refine ⟨fun h => ?_, fun ⟨i, t, e⟩ => ?_⟩
  · rw [show place A s = ⟨none, s⟩ from dif_neg fun ⟨x, e⟩ => h ⟨_, _, e⟩]
    refine ⟨fun _ => rfl, fun π => ?_, fun _ => rfl⟩
    cases pick none π with
    | none => rfl
    | some p => exact p.elim
  · have h : ∃ x : Σ i, (A i).St, (A x.1).claim x.2 = s := ⟨⟨i, t⟩, e⟩
    rw [show place A s = ⟨some h.choose.1, h.choose.2⟩ from dif_pos h]
    exact ⟨_, _, h.choose_spec, fun _ => rfl, fun π => by rw [pick_self]; rfl, fun _ => rfl⟩
end Vrf.Transparency.Post.Trees
