import Vrf.Transparency.Proof.Hidden.Last
/-! # The whole run against the simulator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable {ω : Type} (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  {first : ℕ} {hidden : X → Prop} [Inhabited C] {k : Key} {b : Bool} {D : List X} {π : X → F}
  {H : Host (Mid.Ans X Key S F Sh C P Sd V N) ω} {seen : ω → List (Pk S F × F)} (nice : Nice hidden k H seen)

/-! ## Budgets -/
/-- The rotations that may still come. -/
def Desk.left (t : Desk X Key S F C N) : ℕ := if t.dead then 0 else N - 1 - t.gen
def turns : Call (All X S F C P Sd Z) X F C N → Desk X Key S F C N → ℕ | .rotate _, t => if ¬ t.dead ∧ t.gen.val + 1 < N then 1 else 0 | _, _ => 0
abbrev isPut (q : Call (All X S F C P Sd Z) X F C N) : Bool := q matches .put ..
abbrev isPt (q : Call (All X S F C P Sd Z) X F C N) : Bool := q matches .pass (.inl (.inl (.inr (.inl _))))
theorem calls_mapM {Q : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) (l : List α) :
    Law.Calls o (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact Hop.calls_le (h a) (fun _ => Hop.calls_add (m := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])
theorem server_next (q) (t : Desk X Key S F C N) : Leaves (fun r => r.2.slots.length ≤ t.slots.length + (isPut q).toNat ∧ r.2.left + turns q t ≤ t.left)
    (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) ∧
    Law.Calls (fun x => (asks x).isSome) (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t)
      ((isPt q).toNat + (isPut q).toNat + turns q t * t.slots.length) := by
  have zero {α β} {p : Server X Key S F Sh C P Sd V N α} {f : α → Server X Key S F Sh C P Sd V N β} {n} (h : Law.Calls (fun x => (asks x).isSome) p 0)
    (h' : ∀ a, Law.Calls (fun x => (asks x).isSome) (f a) n) := Hop.calls_le h h' (zero_add n).le
  have none' {α β} (l : List α) (f : α → Server X Key S F Sh C P Sd V N β) (h : ∀ a, Law.Calls (fun x => (asks x).isSome) (f a) 0) :
    Law.Calls (fun x => (asks x).isSome) (l.mapM f) 0 := calls_mapM h l
  have hash (a) : Law.Calls (fun x => (asks x).isSome) (hashOf a : Server X Key S F Sh C P Sd V N _) 0 := calls_map _ (Hop.calls_call _ le_rfl)
  have pl (j : Fin N) (p : Pub S F) (x : X) (y z kind com e) :
    Law.Calls (fun x => (asks x).isSome) (place dig first hidden j p x y z kind com e : Server X Key S F Sh C P Sd V N _) 1 := ⟨le_rfl, fun _ => trivial⟩
  cases q with
  | pass q =>
    refine ⟨Hop.leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩, calls_map _ (Hop.calls_call _ ?_)⟩
    rcases q with (((_ | z | _) | _) | _) <;> simp [asks]
  | put new x₀ x₁ com e =>
    rw [server_put]; split
    · exact ⟨⟨Nat.le_succ _, le_rfl⟩, trivial⟩
    rcases t.slots.find? _ with _ | s
    · refine ⟨Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_,
        zero (hash _) fun _ => zero (Hop.calls_call _ le_rfl) fun _ => Hop.calls_ite trivial (Law.calls_mono (calls_map _ (pl ..)) (by simp))⟩
      split
      · exact ⟨Nat.le_succ _, Nat.zero_le _⟩
      · exact Hop.leaves_map _ fun _ => ⟨by simp [joined], le_rfl⟩
    · refine ⟨?_, Hop.calls_ite trivial (Law.calls_mono (calls_map _ (pl ..)) (by simp))⟩
      simp only [Option.elim, renew]; split
      · exact ⟨Nat.le_succ _, Nat.zero_le _⟩
      · exact Hop.leaves_map _ fun _ => ⟨by simp [updated], le_rfl⟩
  | audit ys =>
    rw [server]; split
    exacts [⟨⟨le_rfl, le_rfl⟩, trivial⟩, ⟨Hop.leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩, calls_map _ (Hop.calls_call _ (Nat.zero_le _))⟩]
  | lookup x =>
    rw [server]; split; exact ⟨⟨le_rfl, le_rfl⟩, trivial⟩
    refine ⟨?_, zero (hash _) fun _ => zero (Hop.calls_call _ le_rfl) fun _ => zero (Hop.calls_call _ le_rfl) fun _ => trivial⟩
    repeat refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    exact ⟨le_rfl, le_rfl⟩
  | rotate e =>
    rw [server_rotate, turns]; split; swap; exact ⟨⟨le_rfl, le_rfl⟩, trivial⟩
    rename_i g
    constructor
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun p _ => Hop.leaves_bind (leaves_labels first _ t.slots) fun ys hy => ?_
      split
      · exact ⟨le_rfl, by simp only [Desk.left, g.1, if_true]; have := g.2; simp; omega⟩
      refine Hop.leaves_bind (leaves_anchors dig first hidden _ p e _) fun r hr =>
        leaves_mono (leaves_carry c dig le cutA cut first _ t _ p r) fun a e => ?_
      rw [show a.2 = _ from e]
      exact ⟨by simp [turned, ← hr.length_eq], by simp only [Desk.left, turned, g.1]; have := g.2; simp; omega⟩
    · refine zero (Hop.calls_call _ le_rfl) fun _ => zero (Hop.calls_call _ le_rfl) fun p => zero (none' _ _ fun _ => Hop.calls_call _ le_rfl) fun ys =>
        Hop.calls_ite trivial (Hop.calls_le (calls_mapM (fun _ => calls_map _ (pl ..)) _) (m := 0) (fun r => ?_) (by simp))
      unfold carry
      refine zero (Hop.calls_call _ le_rfl) fun _ => zero (Hop.calls_call _ le_rfl) fun _ =>
        zero (Hop.calls_each (n := 0) fun _ => zero (hash _) fun _ => zero (Hop.calls_call _ le_rfl) fun _ => trivial) fun _ => ?_
      iterate 3 refine zero (none' _ _ fun _ => Hop.calls_call _ le_rfl) fun _ => ?_
      trivial
  | steal j =>
    rw [server]; split
    exacts [⟨Hop.leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩, calls_map _ (Hop.calls_call _ (Nat.zero_le _))⟩, ⟨⟨le_rfl, le_rfl⟩, trivial⟩]
theorem Rel.sizes {t σ : Desk X Key S F C N} (h : Rel Sh first hidden b D π t σ) : t.slots.length = σ.slots.length ∧ t.left = σ.left := by
  obtain ⟨l, l', e, -, e₂⟩ := blank_eq first hidden t
  rw [← h.eq, e]; exact ⟨e₂.length_eq, rfl⟩
theorem Rel.turns {t σ : Desk X Key S F C N} (h : Rel Sh first hidden b D π t σ) (q : Call (All X S F C P Sd Z) X F C N) : turns q t = turns q σ := by
  cases q <;> simp only [Anchored.turns, h.ys.2.1, h.ys.2.2.2.2]
include nice
theorem one_step (set : Setting F Sh) (q) {ψ ψ' : (_ × Desk X Key S F C N) × ω → ℝ≥0∞} (h1 : ∀ r, ψ r ≤ 1) (hψ : AtMost Sh first hidden b ψ ψ')
    (calm' : ∀ x a u, mean (H (.inl (.pass (.inl (.inr (.name x))))) u) (fun r => ψ' (a, r.2)) = ψ' (a, u))
    {s : (X → F) → Desk X Key S F C N} {σ} (h : ∀ π, Rel Sh first hidden b D π (s π) σ) (u) :
    mean (scatter F D) (fun π => mean (lawWith H (server c dig le cutA cut first hidden b q (s π)) u) ψ) ≤
    mean (lawWith H (sim c dig le cutA cut first hidden k q σ) u) ψ' +
      ((isPut q).toNat + turns q σ * σ.slots.length : ℕ) * ((seen u).length / Fintype.card F) := by
  have plain (hq : ∀ π, Plain first hidden q (s π)) := twins H (scatter F D) (ψ := ψ) (ψ' := ψ') (fun r a u e => by
    have := hψ D a.1 (fun π => (r π).2) a.2 u fun π => (e π).2
    refine le_of_eq_of_le (mean_congr _ fun π _ => ?_) this
    rw [← (e π).1]) _ _ u fun π => plain_step c dig le cutA cut k (h π) q (hq π)
  cases q with
  | put new x₀ x₁ com e =>
    by_cases hq : ¬ Refused first hidden σ new x₀ x₁ ∧ first ≤ σ.gen ∧ hidden x₀ ∧ hidden x₁
    · simpa [turns] using put_step c dig le cutA cut nice h1 hψ calm' h com e u hq
    · refine le_add_right (plain fun π => ?_)
      rw [Plain]; unfold Refused at hq ⊢; rwa [(h π).ys.2.1, (h π).ys.2.2.2.1, (h π).ys.2.2.2.2]
  | rotate e =>
    by_cases hq : (¬ σ.dead ∧ σ.gen.val + 1 < N) ∧ first ≤ σ.gen.val + 1
    · simpa [turns, hq.1] using rotate_step c dig le cutA cut nice set h1 hψ h e u hq
    · exact le_add_right (plain fun π => by rw [Plain]; rwa [(h π).ys.2.1, (h π).ys.2.2.2.2])
  | _ => exact le_add_right (plain fun _ => trivial)
theorem last_run (set : Setting F Sh) (a Q : ℕ) {φ : α → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1)
    (A : Prog (Call (All X S F C P Sd Z) X F C N) (Call.Reply (All.Ans X S F C P Sd V) Key S F Sh C P) α) :
    ∀ a' q' D (s : (X → F) → Desk X Key S F C N) σ u, Law.Calls isPut A a' → Law.Calls isPt A q' → (∀ π, Rel Sh first hidden b D π (s π) σ) →
    σ.slots.length + a' ≤ a → (seen u).length + q' + a' + σ.left * a ≤ Q →
    mean (scatter F D) (fun π => out H (Prod.fst <$> A.serve (server c dig le cutA cut first hidden b) (s π)) u φ) ≤
    out H (Prod.fst <$> A.serve (sim c dig le cutA cut first hidden k) σ) u φ + (a' + σ.left * a : ℕ) * (Q / Fintype.card F) := by
  induction A with
  | ret r => intros; simp [Prog.serve, out_map]
  | draw l f ih =>
    intro a' q' D s σ u c₁ c₂ h b₁ b₂
    simp only [Prog.serve, out_map, out_draw] at ih ⊢
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun x hx => ih x a' q' D s σ u (c₁ x hx) (c₂ x hx) h b₁ b₂
  | ask q f ih =>
    intro a' q' D s σ u c₁ c₂ h b₁ b₂
    simp only [Prog.serve, ← Prog.bind_eq, _root_.map_bind, out_seq]
    let ok (t : Desk X Key S F C N) (w : ω) : Prop := (t.slots.length ≤ σ.slots.length + (isPut q).toNat ∧ t.left + turns q σ ≤ σ.left) ∧
      (seen w).length ≤ (seen u).length + ((isPt q).toNat + (isPut q).toNat + turns q σ * σ.slots.length)
    have e₁ := c₁.1; have e₂ := c₂.1
    have l₁ : turns q σ ≤ σ.left := by
      cases q <;> simp only [turns, Nat.zero_le]
      split <;> rename_i g
      · simp only [Desk.left, g.1]; have := g.2; simp; omega
      · exact Nat.zero_le _
    have l₂ : turns q σ * σ.slots.length ≤ turns q σ * a := Nat.mul_le_mul_left _ (by omega)
    have l₃ : (σ.left - turns q σ) * a + turns q σ * a = σ.left * a := by rw [← add_mul, Nat.sub_add_cancel l₁]
    refine (le_of_eq (mean_congr _ fun π _ => mean_congr _ fun r hr => (if_pos (c := ok r.1.2 r.2) (e := 0) ?_).symm)).trans
      ((one_step c dig le cutA cut nice set q (ψ := fun r => if ok r.1.2 r.2 then
        out H (Prod.fst <$> (f r.1.1).serve (server c dig le cutA cut first hidden b) r.1.2) r.2 φ else 0) (ψ' := fun r => out H (Prod.fst <$> (f r.1.1).serve (sim c dig le cutA cut first hidden k) r.1.2) r.2 φ +
        (a' - (isPut q).toNat + (σ.left - turns q σ) * a : ℕ) * (Q / Fintype.card F)) (fun r => ?_) ?_ ?_ h u).trans ?_)
    · have n := server_next c dig le cutA cut (first := first) (hidden := hidden) (b := b) (V := V) q (s π)
      rw [(h π).sizes.1, (h π).sizes.2, (h π).turns] at n
      exact ⟨lawWith_leaves n.1 u r hr, seen_le nice n.2 u r hr⟩
    · split; exacts [mean_le_one _ fun _ => h1 _, zero_le]
    · intro D r s' σ' u' h'
      by_cases g : ok σ' u'
      · have l₄ : σ'.left * a ≤ (σ.left - turns q σ) * a := Nat.mul_le_mul_right _ (by have := g.1.2; omega)
        have := g.1.1; have := g.2
        refine (mean_mono _ fun π _ => ?_).trans ((ih r (a' - (isPut q).toNat) (q' - (isPt q).toNat) D s' σ' u' (c₁.2 r) (c₂.2 r) h'
          (by omega) (by omega)).trans (by dsimp only; gcongr))
        dsimp only; split; exacts [le_rfl, zero_le]
      · refine (mean_le _ fun π _ => le_of_eq (if_neg ?_)).trans zero_le
        simpa only [ok, (h' π).sizes.1, (h' π).sizes.2] using g
    · intro x r w
      dsimp only; rw [mean_add_const]
      exact congrArg (· + _) (calm (nice.calm x) (Prod.fst <$> (f r.1).serve (sim c dig le cutA cut first hidden k) r.2) (ψ := fun r => φ r.1) (fun a _ => mean_const _ (φ a)) w)
    · rw [mean_add_const, add_assoc]
      refine add_le_add_right ?_ _
      refine (add_le_add_right (mul_le_mul_right (ENNReal.div_le_div_right (Nat.cast_le.2 (show _ ≤ Q by omega)) _) _) _).trans ?_
      rw [← add_mul, ← Nat.cast_add]
      gcongr ?_ * _; exact Nat.cast_le.2 (by omega)
end Vrf.Transparency.Anchored
