import WalkPrivacy.BoundTestDefs
import WalkPrivacy.FixedAnswerRuns
namespace WalkPrivacy
open PrunedLedger
set_option synthInstance.maxSize 4000
variable {U : ℕ} (P : Params) (S : Scheme ℕ)
instance (R : Rec U) (B cm m) : Decidable (Counts P R B cm m) := by unfold Counts; infer_instance
instance (E h) (R : Rec U) (Y) : Decidable (Unlike P E h R Y) := by unfold Unlike; infer_instance
noncomputable def raw (g : Hon U ℕ → Rec U → (Note ℕ → ℕ) → Form → Bool) (s : Bool) (E : Env U ℕ) :
    AdvBox U → Rec U → Hon U ℕ → Box → Option Bool
  | .out b, _, _, _ => some b
  | .boxV x y D k, R, h, B => raw g s E k R h (B.addV P E.H x y D)
  | .move m k, R, h, B =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := moveR P S E h B (m.move s)
    if Counts P R B cm m then if m.chains.flatten.flatten.any (g h R cm) then none
      else raw g s E (k r.1) (R.after m r.1) r.2.1 r.2.2 else some false
  | _, _, _, _ => some false
def above (E : Env U ℕ) (h : Hon U ℕ) (R : Rec U) (_ : Note ℕ → ℕ) (Y : Form) : Bool := Y.pairs ≠ [] ∧
  ((¬ R.Released Y ∧ (R.opened.length ≠ 0 ∨ ∃ v ∈ words Y, R.Shown v ∨ (∃ r ∈ R.rels, v ∈ r.2.eff.A) ∨ ∃ x ∈ R.pks, v = x.2))
    ∨ Unlike P E h R Y)
def under (E : Env U ℕ) (h : Hon U ℕ) (R : Rec U) (cm : Note ℕ → ℕ) (Y : Form) : Bool := Y.pairs ≠ [] ∧
  ((¬ R.Released Y ∧ ∃ v ∈ words Y, (R.Shown v ∨ ∃ r ∈ R.rels, v ∈ r.2.eff.A) ∧
    ∀ t, ∀ x ∈ (R.outs t).filterMap (R.plain t), cm x ≠ v) ∨ Unlike P E h R Y)
theorem le_over : stray (U := U) P ≤ fun _ E h R cm Y => above P E h R cm Y = true := by
  rintro s E h R cm Y ⟨a, b⟩
  refine decide_eq_true ⟨a, b.imp_left fun ⟨b, v, m, c⟩ => ⟨b, ?_⟩⟩
  rcases c with ⟨c | c | ⟨o, c, -⟩ | ⟨x, c, -, d⟩, -⟩ | ⟨p, i, x, c, -⟩
  · exact .inr ⟨v, m, .inl c⟩
  · exact .inr ⟨v, m, .inr (.inl c)⟩
  · exact .inl (List.length_pos_of_mem c).ne'
  · exact .inr ⟨v, m, .inr (.inr ⟨x, c, d⟩)⟩
  · refine .inl fun e => ?_
    rw [List.length_eq_zero_iff] at e
    unfold Rec.plain at c
    split at c
    · rename_i q
      simp only [Rec.note, Rec.made, e, List.find?_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at q
      obtain ⟨_, -, _, -, q⟩ := q; cases congrArg Note.ψ q
    · cases c
theorem under_le : (fun _ E h R cm Y => under P E h R cm Y = true) ≤ stray (U := U) P := fun s E h R cm Y c =>
  (of_decide_eq_true c).imp_right (.imp_left fun ⟨b, v, m, c, d⟩ => ⟨b, v, m, .inl ⟨c.imp_right .inl, d⟩⟩)

variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
theorem World.run_mono {Bk} (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) {hv} {g g' : Test U} (c : g ≤ g')
    {s τ ξ E a} (A) : ∀ R h B n, w.run P S hv g' s τ ξ E a A R h B n = w.run P S hv g s τ ξ E a A R h B n ∨
      (w.run P S hv g' s τ ξ E a A R h B n).isFound := by
  induction A with
  | out b => intros; exact .inl rfl
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [World.run]
    generalize cmOf _ _ = cm
    generalize moveR P S E h B (m.move s) = r
    split
    · exact .inl rfl
    cases f : List.find? _ _ with
    | some Y => exact .inr rfl
    | none =>
      rw [List.find?_eq_none.2 fun Y hY e => List.find?_eq_none.1 f Y hY
        (by simpa using c _ _ _ _ _ _ (by simpa using e))]
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> (try split_ifs) <;> first | exact ih _ _ _ _ _ _ | exact .inl rfl

variable (w : World U Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) {τ : Tau} (hc : ∀ m, w.chk τ m ())
include hc
theorem prog_lift (a) (A : AdvBox U) : ∀ d n, Moves A d → n + d ≤ Q → w.prog τ a (lift A) n = A := by
  induction A with
  | out b => intros; rfl
  | boxV x y D k ih => intro d n c l; exact congrArg _ (ih d n c l)
  | move m k ih =>
    intro d n c l
    have := c.1
    simp only [lift, World.prog, hc, if_true]
    refine congrArg _ (funext fun r => ?_)
    cases r <;> simp only [dif_pos (show n < Q by omega)] <;> exact ih _ _ _ (c.2 _) (by omega)
  | _ => intro _ _ c; exact c.elim

theorem run_lift {s ξ E a} (g : Env U ℕ → Hon U ℕ → Rec U → (Note ℕ → ℕ) → Form → Bool) (A : AdvBox U) : ∀ d n R h B, Moves A d → n + d ≤ Q →
    (w.run P S False (fun _ E h R cm Y => g E h R cm Y = true) s τ ξ E a (lift A) R h B n).code
      = raw P S (g (host E)) s E A R h B := by
  induction A with
  | out b => intros; rfl
  | boxV x y D k ih => intro d n R h B c l; exact ih d n _ _ _ c l
  | move m k ih =>
    intro d n R h B c l
    have := c.1
    simp only [lift, World.run, raw, hc, true_and, false_and, if_false]
    generalize cmOf _ _ = cm
    by_cases q : Counts P R B cm m
    swap; · rw [if_pos q, if_neg q]; rfl
    rw [if_neg (not_not.mpr q), if_pos q]
    cases f : List.find? _ _ with
    | some Y =>
      rw [if_pos (List.any_eq_true.2 ⟨Y, List.mem_of_find?_eq_some f, by simpa using List.find?_some f⟩)]; rfl
    | none =>
      rw [if_neg fun e => (List.any_eq_true.1 e).elim fun Y e => List.find?_eq_none.1 f Y e.1 (by simpa using e.2)]
      generalize moveR P S E h B (m.move s) = r
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [dif_pos (show n < Q by omega)] <;>
        exact ih _ _ _ _ _ _ (c.2 _) (by omega)
  | _ => intro _ _ _ _ _ c; exact c.elim
omit hc

theorem moves_start (k) (h : ∀ X Y Y', Moves (k X Y Y') 1) : Moves (start k) 6 := by
  refine ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩
  cases r <;> try trivial
  refine ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩
  cases r <;> try trivial
  refine ⟨by omega, fun r => ?_⟩
  cases r <;> first | trivial | exact h _ _ _
theorem moves_credit (b a f) : Moves (credit b a f) 6 :=
  moves_start _ fun _ _ _ => ⟨by omega, fun r => by dsimp only; split <;> trivial⟩
noncomputable def toyRun (g : Env 2 ℕ → _) (s : Bool) (A : AdvBox 2) :=
  raw ToySizeRuns.P ToySizeRuns.S (g (host toyE)) s toyE A (.init (·.tx ToySizeRuns.H)) ⟨[], [], []⟩ ⟨[], []⟩
theorem runs1 : ∀ s, toyRun (above ToySizeRuns.P) s (credit 1 (chg 2) remix) = some true ∧
    toyRun (above ToySizeRuns.P) s (credit 0 (chg 1) remix) = some true ∧ toyRun (above ToySizeRuns.P) s (credit 1 paid remix) = some true ∧
    toyRun (above ToySizeRuns.P) s (credit 0 used remix) = some true ∧
    toyRun (above ToySizeRuns.P) s (credit 1 used fun _ _ => foreign 5 12) = some true ∧
    toyRun (above ToySizeRuns.P) s (credit 1 used fun _ _ => foreign 77 12) = some false ∧
    toyRun (above ToySizeRuns.P) s (credit 0 used fun _ _ => foreign 77 12) = some false ∧
    toyRun (above ToySizeRuns.P) s (start fun _ Y Y' => .out (Y.e = 0 ∧ Y.fee = 1 ∧ Y'.e = 1 ∧ Y'.fee = 2)) = some true := by
  decide +kernel
theorem moves_minted (b t) : Moves (minted b t) 6 := ⟨by omega, fun r => by
  dsimp only; split
  · exact ⟨by omega, fun r => by dsimp only; split <;> trivial⟩
  · trivial⟩
theorem runs3 : ∀ s, toyRun (above ToySizeRuns.P) s (minted 1 true) = some true ∧
    toyRun (above ToySizeRuns.P) s (minted 0 false) = some false ∧ toyRun (above ToySizeRuns.P) s (minted 1 false) = some false := by
  decide +kernel
theorem runs2 : ∀ s, toyRun (under ToySizeRuns.P) s (credit 1 paid fun Y _ => {Y with fee := 2}) = none ∧
    toyRun (under ToySizeRuns.P) s (credit 1 paid fun Y Y' => {Y with pairs := Y'.pairs}) = none ∧
    toyRun (under ToySizeRuns.P) s (credit 1 paid fun Y _ => {Y with fee := 9}) = none ∧
    toyRun (under ToySizeRuns.P) s (credit 1 used fun Y _ => foreign 5 Y.cms) = none ∧
    toyRun (under ToySizeRuns.P) s (credit 1 used fun Y _ => {foreign 5 12 with eff := ⟨1, 0, 5, [], [], Y.eff.A⟩}) = none ∧
    toyRun (under ToySizeRuns.P) s (credit 1 (fun t => if t then paid t else chg 1 t) fun Y _ => {Y with cms := 14}) = none ∧
    toyRun (fun _ _ _ _ _ => false) s (credit 1 (fun t => if t then paid t else chg 1 t) fun Y _ => {Y with cms := 14}) = some s := by
  decide +kernel
end WalkPrivacy
