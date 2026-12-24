import Vrf.Symmetric.ManyPredict.Proof.Relay
/-! # The predictor, with checks made at points -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Ideal.Many.Predict
open Classical Common Qrom Function Vole
open Vrf.Core hiding Played
open Ideal.Predict (No nans)
open scoped ENNReal
variable {Z G K A Pk α β : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ} [Fintype A] [Nonempty A] {Seen : Pk → Type}
  (see : Option (Sec M m × A) → (p : Pk) → Seen p) (pk : Pks M m)
abbrev owners := probedBy (M.keyed.crowd m) see
abbrev Entry (M : Mode V RG K) (m : ℕ) := Fin m × M.In
def point (x : Entry M m) : Low M m Seen M.X := .ask (.inl (.inl (.inl (pts pk x)))) fun v => .ret (M.block _ v)
def raw (i : Fin m) (h y : M.X) : Low M m Seen Bool := .ask (.inr (.peek (.inr (i, h, y)))) .ret
def wrap : (c : M.Call ⊕ (owners see).Ask) → Cache M m → Low M m Seen (Two M.Ans (owners see).Reply c × Cache M m)
  | .inl z, C => (·, C) <$> .ask (.inl z) .ret
  | .inr (.output x), C => point pk x >>= fun h => .ask (.inr (.output x)) fun y => .ret (y, (x, h, y.getD 0) :: C)
  | .inr (.act a), _ => a.elim
  | .inr (.peek (.inl p)), C => (·, C) <$> .ask (.inr (.peek (.inl p))) .ret
  | .inr (.peek (.inr g)), C => (·, C) <$> (point pk g.1 >>= fun h =>
      (C.find? fun e => decide (e.1.1 = g.1.1 ∧ e.2.1 = h)).elim (raw g.1.1 h g.2) fun e => pure (decide (e.2.2 = g.2)))
def tail (C : Cache M m) (g : Entry M m × M.X) (rest : Low M m Seen Prop) (h : M.X) : Low M m Seen Prop :=
  if ∃ e ∈ C, e.1.1 = g.1.1 ∧ e.2.1 = h then .ask (.inr (.output g.1)) fun _ => .ret False
  else raw g.1.1 h g.2 >>= fun b => bif b then pure True else rest
/-- The guesses are checked. A guess at the point of a requested input is requested. -/
def last (C : Cache M m) : List (Entry M m × M.X) → Low M m Seen Prop
  | [] => pure False
  | g :: l => if ∃ e ∈ C, e.1 = g.1 then last C l else point pk g.1 >>= tail C g (last C l)
def wrapped (g : ℕ) (B : (owners see).Player (List (Entry M m × M.X))) (pk : Pks M m) : Low M m Seen Prop :=
  (B pk).serve (wrap see pk) [] >>= fun r => last pk r.2 (r.1.take g)
abbrev LowCall (M : Mode V RG K) (m : ℕ) (Pk : Type) := M.Call ⊕ Ask (pool M m) Empty (Raw M m Pk)
theorem last_calls (o : LowCall M m Pk → Bool) {a b : ℕ} (C)
    (h : ∀ z x, (o (.inl (.inl z))).toNat + (o (.inr (.peek (.inr x)))).toNat ≤ a) (h' : ∀ x, (o (.inr (.output x))).toNat ≤ b)
    (l : List (Entry M m × M.X)) : Law.Calls o (last (Seen := Seen) pk C l) (a * l.length + b) := by
  induction l with
  | nil => trivial
  | cons g l ih =>
    rw [last, List.length_cons, Nat.mul_succ]
    split
    · exact lawCalls_mono ih (by omega)
    have h1 := h (.inl (pts pk g.1))
    refine ⟨by have := h1 (g.1.1, 0, 0); omega, fun v => ?_⟩
    show Law.Calls o (tail _ _ _ _) _
    unfold tail
    split
    · exact ⟨by have := h1 (g.1.1, 0, 0); have := h' g.1; omega, fun _ => trivial⟩
    · refine ⟨by have := h1 (g.1.1, M.block _ v, g.2); omega, fun b => ?_⟩
      cases b
      · exact lawCalls_mono ih (by have := h1 (g.1.1, M.block _ v, g.2); omega)
      · trivial
variable {pk} {B : (owners see).Player (List (Entry M m × M.X))} {g q d h : ℕ}
theorem after_last {o : LowCall M m Pk → Bool} {a b : ℕ}
    (h₁ : ∀ z x, (o (.inl (.inl z))).toNat + (o (.inr (.peek (.inr x)))).toNat ≤ a) (h₂ : ∀ x, (o (.inr (.output x))).toNat ≤ b)
    (r : List (Entry M m × M.X) × Cache M m) : Law.Calls o (last (Seen := Seen) pk r.2 (r.1.take g)) (a * g + b) :=
  lawCalls_mono (last_calls pk o _ h₁ h₂ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_take_le ..)) _)
theorem wrap_reads {o : M.Call ⊕ (owners see).Ask → Bool} {o' : LowCall M m Pk → Bool}
    (h₁ : ∀ z, (o' (.inl z)).toNat ≤ (o (.inl z)).toNat) (h₂ : ∀ p, (o' (.inr (.peek (.inl p)))).toNat ≤ (o (.inr (.peek (.inl p)))).toNat)
    (h₃ : ∀ z x g, (o' (.inl (.inl z))).toNat + (o' (.inr (.peek (.inr x)))).toNat ≤ (o (.inr (.peek (.inr g)))).toNat) (x C)
    (hx : (owners see).mark x) : ∃ f, Reads (mark (M := pool M m)) o' f (if o x then 1 else 0) ∧ wrap see pk x C = (·, C) <$> f := by
  have e (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [e]
  rcases x with z | x | a | p | g
  · exact ⟨.ask (.inl z) .ret, ⟨rfl, h₁ z, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨.ask (.inr (.peek (.inl p))) .ret, ⟨rfl, h₂ p, fun _ => trivial⟩, rfl⟩
  · have h := h₃ (.inl (pts pk g.1))
    refine ⟨_, ?_, rfl⟩
    refine ⟨rfl, by have := h (g.1.1, 0, 0) g; omega, fun v => ?_⟩
    show Reads _ _ (Option.elim (C.find? _) _ _) _
    cases C.find? _
    · exact ⟨rfl, by have := h (g.1.1, M.block _ v, g.2) g; omega, fun _ => trivial⟩
    · trivial
theorem wrap_calls {o : M.Call ⊕ (owners see).Ask → Bool} {o' : LowCall M m Pk → Bool} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x C, (owners see).mark x → ∃ f, Reads (mark (M := pool M m)) o' f (if o x then 1 else 0) ∧ wrap see pk x C = (·, C) <$> f)
    (h' : ∀ z x, (o' (.inl (.inl z))).toNat + (o' (.inr (.output x))).toNat ≤ k * (o (.inr (.output x))).toNat) (x C) :
    Law.Calls o' (wrap see pk x C) (k * (o x).toNat) := by
  by_cases hx : (owners see).mark x
  · obtain ⟨f, a, e⟩ := h x C hx
    rw [e]
    exact lawCalls_map _ (lawCalls_mono a.calls (by cases o x <;> simp [hk]))
  rcases x with z | x | a | p
  · exact (hx rfl).elim
  · have := h' (.inl (pts pk x)) x
    exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  · exact a.elim
  · exact (hx rfl).elim
theorem wrapped_perm {j} (c : Played (owners see).mark Mode.onP j q d h B) :
    Played (mark (M := pool M m)) (onP (M := pool M m)) j q d (h + g) (wrapped see g B) := by
  have r (pk) := wrap_reads see (pk := pk) (o := Mode.onP) (o' := onP (M := pool M m)) (fun z => by cases z <;> rfl) (fun _ => le_rfl) fun _ _ _ => le_rfl
  have := played_wide (n := 0) 1 c id r (fun pk => wrap_calls see le_rfl (r pk) fun _ _ => le_rfl) (pre := pure) (fun _ => trivial) (fun _ => [])
    fun pk => after_last (g := g) (pk := pk) (o := onP (M := pool M m)) (a := 1) (b := 0) (fun _ _ => le_rfl) fun _ => le_rfl
  simp only [zero_add, one_mul, add_zero] at this; exact this
theorem wrapped_hash (c : Counted (owners see).mark M.onChecksAny 1 q d h (B pk)) :
    Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 q d (2 * h + g + 1) (wrapped see g B pk) := by
  have one (z) : (onH (M := pool M m) (Act := Empty) (Peek := Raw M m Pk) (.inl (.inl z))).toNat ≤ 1 := Bool.toNat_le _
  have r := wrap_reads see (pk := pk) (o := M.onChecksAny) (o' := onH (M := pool M m)) (fun z => by rcases z with (_ | _) | _ <;> rfl) (fun _ => le_rfl)
    fun z _ _ => one z
  have := ((closed _ _ _ _ _ _).2 _ _ _ _ (Ideal.Predict.counted_times 2 c r (wrap_calls see one_le_two r fun z _ => Nat.succ_le_succ (one z)) [])).2.2.1 _ _ _
    (after_last (g := g) (pk := pk) (o := onH (M := pool M m)) (a := 1) (b := 1) (fun z _ => one z) fun _ => le_rfl)
  simpa [add_assoc, wrapped] using this
theorem wrapped_req {n} (c : Law.Calls Mode.requests (B pk) n) : Law.Calls (req (M := pool M m)) (wrapped see g B pk) (n + 1) := by
  have r := wrap_reads see (pk := pk) (o := Mode.requests) (o' := req (M := pool M m)) (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ _ => le_rfl
  simpa [wrapped] using lawCalls_bind (Modes.calls_serve (fun x C => by simpa using wrap_calls see le_rfl r (fun _ _ => le_rfl) x C) c [])
    (after_last (g := g) (pk := pk) (o := req (M := pool M m)) (a := 0) (b := 1) (fun _ _ => le_rfl) fun _ => le_rfl)

/-- With no keys, no check passes. -/
theorem never (t : Table (Two V RG)) (P) (C l s) : ∀ r ∈ (fixed t ((last pk C l).serve (below nans (blank see) pk P none) s)).support, ¬ r.1 := by
  induction l with
  | nil => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact id
  | cons g l ih =>
    rw [last]
    split
    · exact ih
    show ∀ r ∈ (fixed t (Prog.serve _ (tail C g (last pk C l) (M.block _ (t (.inl (pts pk g.1))))) s)).support, _
    unfold tail
    split
    · exact serve_leaves (P := fun a : Prop => ¬ a) (p := .ask _ fun _ => .ret False) (fun _ => id) _ t s
    · exact ih
variable (t : Table (Two V RG)) (P : Equiv.Perm M.X) (k : Sec M m × A) (c : Fin m → M.X)
def hx (x : Entry M m) : M.X := M.block _ (t (.inl (pts pk x)))
def Right (e : Entry M m × M.X × M.X) : Prop := e.2.1 = hx (pk := pk) t e.1 ∧ e.2.2 = P (e.2.1 + M.inn (k.1 e.1.1)) + M.out (k.1 e.1.1)
structure Inv (l : (owners see).Log) (C : Cache M m) (s : State M m Seen) : Prop where
  (c : ∀ e ∈ C, Right (pk := pk) t P k e) (s' : ∀ e ∈ s.1, Right (pk := pk) t P k e)
  (same : ∀ x, (∃ e ∈ C, e.1 = x) ↔ ∃ e ∈ s.1, e.1 = x) (log : ∀ x, (∃ e ∈ C, e.1 = x) → ∃ r, ⟨.output x, r⟩ ∈ l)
variable {t P k c}
theorem Inv.fresh {l C s} (i : Inv see (pk := pk) t P k l C s) (far : ∀ x, hx (pk := pk) t x ≠ c x.1) (x : Entry M m)
    (n : ¬ ∃ e ∈ C, e.1.1 = x.1 ∧ e.2.1 = hx (pk := pk) t x) : ¬ Used c s.1 x.1 (hx (pk := pk) t x) := by
  rintro (u | ⟨e, he, a, z⟩)
  · exact far x u.symm
  obtain ⟨e', m, y⟩ := (i.same e.1).2 ⟨e, he, rfl⟩
  exact n ⟨e', m, by rw [y, a], by rw [(i.c _ m).1, y, ← (i.s' _ he).1, z]⟩
def Twice (l : Cache M m) : Prop := ¬ (l.map fun e => (e.1.1, e.2.1)).Nodup
theorem coupled (far : ∀ x, hx (pk := pk) t x ≠ c x.1) (p : Prog _ (Two M.Ans (owners see).Reply) (List (Entry M m × M.X))) (l C s)
    (i : Inv see (pk := pk) t P k l C s) :
    mean (fixed (join t (both P)) (p.serve (owners see).host (pk, k, l) >>= fun r => (owners see).predicts g r.1 r.2)) ind ≤
      mean (fixed t ((p.serve (wrap see pk) C >>= fun r => last pk r.2 (r.1.take g)).serve (mid see pk c P true k) s))
        fun r => ind (r.1 ∨ Twice r.2.1) := by
  let v (x : Entry M m) := P (hx (pk := pk) t x + M.inn (k.1 x.1)) + M.out (k.1 x.1)
  induction p generalizing l C s with
  | ret w =>
    have e : fixed (join t (both P)) ((owners see).predicts g w (pk, k, l)) = .pure (∃ a ∈ w.take g,
        System.Fresh l a.1 ∧ some (v a.1) = some a.2) := Math.fixed_anyOf _ _ _ _ fun _ _ => rfl
    refine (congrArg (mean · ind) e).le.trans ((mean_pure ..).le.trans ?_)
    show _ ≤ mean (fixed t ((last pk C (w.take g)).serve _ s)) _
    induction w.take g with
    | nil => simp
    | cons a u ih =>
      rw [last]
      split
      · next n =>
        refine le_trans (ind_mono ?_) ih
        rintro ⟨b, hb, f⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨r, hr⟩ := i.log _ n; exact (f.1.2 r hr).elim
        · exact ⟨b, hb, f⟩
      next n =>
      show _ ≤ mean (fixed t (Prog.serve _ (tail C a (last pk C u) (hx (pk := pk) t a.1)) s)) _
      unfold tail
      split
      · next o =>
        obtain ⟨e, he, o₁, o⟩ := o
        obtain ⟨e', he', x⟩ := (i.same e.1).1 ⟨e, he, rfl⟩
        have f : s.1.find? (fun e => @decide (e.1 = a.1) (propDecidable _)) = none :=
          List.find?_eq_none.2 fun y hy z => n ((i.same _).2 ⟨y, hy, by simpa using z⟩)
        simp only [Prog.serve, mid, below, owner, f]
        refine (ind_le_one _).trans (le_trans ?_ (mean_pure ..).ge)
        refine (ind_pos (.inr fun nd => ?_)).ge
        simp only [List.map_append, List.nodup_append, List.map_cons, List.map_nil] at nd
        exact nd.2.2 _ (List.mem_map_of_mem he') _ (.head _) (by rw [(i.s' _ he').1, x, ← (i.c _ he).1, o, o₁]; rfl)
      · next o =>
        by_cases z : v a.1 = a.2
        · have : decide (true ∧ ¬ Used c s.1 a.1.1 (hx (pk := pk) t a.1) ∧ v a.1 = a.2) = true := decide_eq_true ⟨rfl, i.fresh see far _ o, z⟩
          refine (ind_le_one _).trans ?_
          show _ ≤ mean (fixed t (Prog.serve _ (bif decide _ then _ else _) s)) _
          erw [this]
          exact le_trans (by exact (ind_pos (.inl trivial)).ge) (mean_pure ..).ge
        · show _ ≤ mean (fixed t (Prog.serve _ (bif decide _ then _ else _) s)) _
          erw [decide_eq_false fun y : true ∧ _ ∧ _ => z y.2.2]
          refine le_trans (ind_mono ?_) ih
          rintro ⟨b, hb, f⟩
          rcases List.mem_cons.1 hb with rfl | hb
          exacts [(z (Option.some.inj f.2)).elim, ⟨b, hb, f⟩]
  | draw d f ih => exact (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b l C s i).trans (mean_bind ..).ge)
  | ask x f ih =>
    rcases x with (z | x) | x | a | p | a
    iterate 2 exact ih _ l C s i
    · have key (s') (i' : ∀ e ∈ s'.1, Right (pk := pk) t P k e) (sm : ∀ z, (∃ e ∈ s'.1, e.1 = z) ↔ x = z ∨ ∃ e ∈ s.1, e.1 = z) :=
        ih (some (v x)) (⟨.output x, some (v x)⟩ :: l) ((x, hx (pk := pk) t x, v x) :: C) s' ⟨List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, i.c⟩, i',
          fun z => by rw [sm, ← i.same]; simp only [List.exists_mem_cons_iff], fun z h => by
            rcases (List.exists_mem_cons_iff ..).1 h with rfl | h
            exacts [⟨_, .head _⟩, (i.log z h).imp fun _ => .tail _]⟩
      refine le_trans (le_of_eq rfl) ?_
      show _ ≤ mean (fixed t (below nans (blank see) pk P (some k.1) (.inr (.output x)) s >>= _)) _
      simp only [below, owner]
      split
      · next e he =>
        have e1 : e.1 = x := by simpa using List.find?_some he
        have n := List.mem_of_find?_eq_some he
        have e2 : e.2.2 = v x := by rw [(i.s' e n).2, (i.s' e n).1, e1]
        rw [e2]
        exact key (s.1, _) i.s' fun z => ⟨.inr, fun h => h.elim (fun h => ⟨e, n, e1.trans h⟩) id⟩
      · exact key (s.1 ++ [(x, _, _)], _) (fun e he => (List.mem_append.1 he).elim (i.s' e) fun h => by
          rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩) fun z => by
            simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_comm]
    · exact a.elim
    · exact ih _ l C s i
    · refine le_trans (le_of_eq rfl) ((ih (decide (v a.1 = a.2)) l C s i).trans (le_of_eq ?_))
      show _ = mean (fixed t (Prog.serve _ ((((·, C) <$> Option.elim (C.find? fun e => decide (e.1.1 = a.1.1 ∧ e.2.1 = hx (pk := pk) t a.1)) _ _) >>= _) >>= _) s)) _
      rcases e : C.find? _ with _ | y
      · have o := i.fresh see far a.1 fun ⟨y, hy, z⟩ => by simpa [z] using List.find?_eq_none.1 e y hy
        rw [show decide (v a.1 = a.2) = decide (true ∧ ¬ Used c s.1 a.1.1 (hx (pk := pk) t a.1) ∧ v a.1 = a.2) from
          decide_eq_decide.2 ⟨fun z => ⟨rfl, o, z⟩, fun z => z.2.2⟩]
        rfl
      · have e1 : y.1.1 = a.1.1 ∧ y.2.1 = hx (pk := pk) t a.1 := by simpa using List.find?_some e
        rw [show v a.1 = y.2.2 by simp only [v]; rw [← e1.1, ← e1.2, ← (i.c y (List.mem_of_find?_eq_some e)).2]]; rfl
end Vrf.Symmetric.Ideal.Many.Predict
