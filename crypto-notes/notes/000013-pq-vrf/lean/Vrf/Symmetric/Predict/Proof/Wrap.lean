import Vrf.Symmetric.Predict.Proof.Relay
import Vrf.Symmetric.Ideal.Proof.Games
import Vrf.Math.Tables
/-! # The predictor, with checks made at points -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Ideal.Predict
open Classical Common Vrf.Core Qrom Function Vole
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {Z G K A Pk α β σ Q Q' : Type} {V : Z → Type} {RG : G → Type} {R : Q → Type} {R' : Q' → Type}

theorem counted_times {a o : Q → Bool} {a' o' : Q' → Bool} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {j q d h} (k : ℕ)
    (c : Counted a o j q d h p) (pw : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host x s = (·, s) <$> g)
    (u : ∀ x s, Law.Calls o' (host x s) (k * (o x).toNat)) (s : σ) : Counted a' o' j q d (k * h) (p.serve host s) := by
  simpa using (counted_wide (host := fun _ : Unit => host) (n := 0) (pre := pure ()) k c (fun _ => pw) (fun _ => u) trivial fun _ => s).map Prod.fst
variable {M : Mode V RG K} [Fintype A] [Nonempty A] {Seen : Pk → Type} (see : Option (M.Key × A) → (p : Pk) → Seen p) (pk : M.S × M.R)
abbrev Low (M : Mode V RG K) (Seen : Pk → Type) := Prog (M.Call ⊕ Ask M Empty (Raw M)) (Rep M No (Saw M Seen))
abbrev Cache (M : Mode V RG K) := List (M.In × M.X × M.X)
def point (x : M.In) : Low M Seen M.X := .ask (.inl (.inl (.inl (M.inputAt pk x)))) fun v => .ret (M.block _ v)
def raw (h y : M.X) : Low M Seen Bool := .ask (.inr (.peek (.inr (h, y)))) .ret
def wrap : (c : M.Call ⊕ (M.probed see).Ask) → Cache M → Low M Seen (Two M.Ans (M.probed see).Reply c × Cache M)
  | .inl z, C => (·, C) <$> .ask (.inl z) .ret
  | .inr (.output x), C => point pk x >>= fun h => .ask (.inr (.output x)) fun y => .ret (y, (x, h, y.getD 0) :: C)
  | .inr (.act a), _ => a.elim
  | .inr (.peek (.inl p)), C => (·, C) <$> .ask (.inr (.peek (.inl p))) .ret
  | .inr (.peek (.inr g)), C => (·, C) <$> (point pk g.1 >>= fun h =>
      (C.find? (·.2.1 = h)).elim (raw h g.2) fun e => pure (decide (e.2.2 = g.2)))
def tail (C : Cache M) (g : M.In × M.X) (rest : Low M Seen Prop) (h : M.X) : Low M Seen Prop :=
  if ∃ e ∈ C, e.2.1 = h then .ask (.inr (.output g.1)) fun _ => .ret False else raw h g.2 >>= fun b => bif b then pure True else rest
/-- The guesses are checked. A guess at the point of a requested input is requested. -/
def last (C : Cache M) : List (M.In × M.X) → Low M Seen Prop
  | [] => pure False
  | g :: l => if ∃ e ∈ C, e.1 = g.1 then last C l else point pk g.1 >>= tail C g (last C l)
def wrapped (g : ℕ) (B : (M.probed see).Player (List (M.In × M.X))) (pk : M.S × M.R) : Low M Seen Prop :=
  (B pk).serve (wrap see pk) [] >>= fun r => last pk r.2 (r.1.take g)
omit [Fintype A] [Nonempty A] in
theorem last_calls (o : M.Call ⊕ Ask M Empty (Raw (Pk := Pk) M) → Bool) {a b : ℕ} (C)
    (h : ∀ z x y, (o (.inl (.inl z))).toNat + (o (.inr (.peek (.inr (x, y))))).toNat ≤ a) (h' : ∀ x, (o (.inr (.output x))).toNat ≤ b)
    (l : List (M.In × M.X)) : Law.Calls o (last (Seen := Seen) pk C l) (a * l.length + b) := by
  induction l with
  | nil => trivial
  | cons g l ih =>
    rw [last, List.length_cons, Nat.mul_succ]
    split
    · exact lawCalls_mono ih (by omega)
    have h1 := h (.inl (M.inputAt pk g.1))
    refine ⟨by have := h1 0 0; omega, fun v => ?_⟩
    show Law.Calls o (tail _ _ _ _) _
    unfold tail
    split
    · exact ⟨by have := h1 0 0; have := h' g.1; omega, fun _ => trivial⟩
    · refine ⟨by have := h1 (M.block _ v) g.2; omega, fun b => ?_⟩
      cases b
      · exact lawCalls_mono ih (by have := h1 (M.block _ v) g.2; omega)
      · trivial
variable {pk} {B : (M.probed see).Player (List (M.In × M.X))} {g q d h : ℕ}
theorem after_last {o : M.Call ⊕ Ask M Empty (Raw (Pk := Pk) M) → Bool} {a b : ℕ}
    (h₁ : ∀ z x y, (o (.inl (.inl z))).toNat + (o (.inr (.peek (.inr (x, y))))).toNat ≤ a) (h₂ : ∀ x, (o (.inr (.output x))).toNat ≤ b)
    (r : List (M.In × M.X) × Cache M) : Law.Calls o (last (Seen := Seen) pk r.2 (r.1.take g)) (a * g + b) :=
  lawCalls_mono (last_calls pk o _ h₁ h₂ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_take_le ..)) _)
theorem wrap_reads {o : M.Call ⊕ (M.probed see).Ask → Bool} {o' : M.Call ⊕ Ask M Empty (Raw (Pk := Pk) M) → Bool}
    (h₁ : ∀ z, (o' (.inl z)).toNat ≤ (o (.inl z)).toNat) (h₂ : ∀ p, (o' (.inr (.peek (.inl p)))).toNat ≤ (o (.inr (.peek (.inl p)))).toNat)
    (h₃ : ∀ z x y g, (o' (.inl (.inl z))).toNat + (o' (.inr (.peek (.inr (x, y))))).toNat ≤ (o (.inr (.peek (.inr g)))).toNat) (x C)
    (hx : (M.probed see).mark x) : ∃ f, Reads mark o' f (if o x then 1 else 0) ∧ wrap see pk x C = (·, C) <$> f := by
  have e (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [e]
  rcases x with z | x | a | p | g
  · exact ⟨.ask (.inl z) .ret, ⟨rfl, h₁ z, fun _ => trivial⟩, rfl⟩
  · cases hx
  · cases hx
  · exact ⟨.ask (.inr (.peek (.inl p))) .ret, ⟨rfl, h₂ p, fun _ => trivial⟩, rfl⟩
  · have h := h₃ (.inl (M.inputAt pk g.1))
    refine ⟨_, ?_, rfl⟩
    refine ⟨rfl, by have := h 0 0 g; omega, fun v => ?_⟩
    show Reads _ _ (Option.elim (C.find? _) _ _) _
    cases C.find? _
    · exact ⟨rfl, by have := h (M.block _ v) g.2 g; omega, fun _ => trivial⟩
    · trivial
theorem wrap_calls {o : M.Call ⊕ (M.probed see).Ask → Bool} {o' : M.Call ⊕ Ask M Empty (Raw (Pk := Pk) M) → Bool} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x C, (M.probed see).mark x → ∃ f, Reads mark o' f (if o x then 1 else 0) ∧ wrap see pk x C = (·, C) <$> f)
    (h' : ∀ z x, (o' (.inl (.inl z))).toNat + (o' (.inr (.output x))).toNat ≤ k * (o (.inr (.output x))).toNat) (x C) :
    Law.Calls o' (wrap see pk x C) (k * (o x).toNat) := by
  by_cases hx : (M.probed see).mark x
  · obtain ⟨f, a, e⟩ := h x C hx
    rw [e]
    have : ∀ {β} {f : Low M Seen β} {j}, Reads mark o' f j → Law.Calls o' f j := fun {_ f j} h => by
      induction f generalizing j with
      | ret => trivial
      | draw => exact h.elim
      | ask x f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
    exact lawCalls_map _ (lawCalls_mono (this a) (by cases o x <;> simp [hk]))
  rcases x with z | x | a | p
  · exact (hx rfl).elim
  · have := h' (.inl (M.inputAt pk x)) x
    exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  · exact a.elim
  · exact (hx rfl).elim
theorem wrapped_perm {j} (c : Counted (M.probed see).mark Mode.onP j q d h (B pk)) : Counted mark onP j q d (h + g) (wrapped see g B pk) := by
  have r := wrap_reads see (pk := pk) (o := Mode.onP) (o' := onP) (fun z => by cases z <;> rfl) (fun _ => le_rfl) fun _ _ _ _ => le_rfl
  have := ((closed _ _ _ _ _ _).2 _ _ _ _ (counted_times 1 c r (wrap_calls see le_rfl r fun _ _ => le_rfl) [])).2.2.1 _ _ _
    (after_last (g := g) (pk := pk) (o := onP) (a := 1) (b := 0) (fun _ _ _ => le_rfl) fun _ => le_rfl)
  simpa [wrapped] using this
theorem wrapped_hash (c : Counted (M.probed see).mark (M.onChecks see) 1 q d h (B pk)) :
    Counted mark onH 1 q d (2 * h + g + 1) (wrapped see g B pk) := by
  have one (z) : (onH (M := M) (Act := Empty) (Peek := Raw (Pk := Pk) M) (.inl (.inl z))).toNat ≤ 1 := Bool.toNat_le _
  have r := wrap_reads see (pk := pk) (o := M.onChecks see) (o' := onH) (fun z => by rcases z with (_ | _) | _ <;> rfl) (fun _ => le_rfl)
    fun z _ _ _ => one z
  have := ((closed _ _ _ _ _ _).2 _ _ _ _ (counted_times 2 c r (wrap_calls see one_le_two r fun z _ => Nat.succ_le_succ (one z)) [])).2.2.1 _ _ _
    (after_last (g := g) (pk := pk) (o := onH) (a := 1) (b := 1) (fun z _ _ => one z) fun _ => le_rfl)
  simpa [add_assoc, wrapped] using this
theorem wrapped_req {n} (c : Law.Calls Mode.requests (B pk) n) : Law.Calls req (wrapped see g B pk) (n + 1) := by
  have r := wrap_reads see (pk := pk) (o := Mode.requests) (o' := req) (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ _ _ => le_rfl
  simpa [wrapped] using lawCalls_bind (Modes.calls_serve (fun x C => by simpa using wrap_calls see le_rfl r (fun _ _ => le_rfl) x C) c [])
    (after_last (g := g) (pk := pk) (o := req) (a := 0) (b := 1) (fun _ _ _ => le_rfl) fun _ => le_rfl)

/-- With no key, no check passes. -/
theorem never (t : Table (Two V RG)) (P) (C l s) : ∀ r ∈ (fixed t ((last pk C l).serve (below M nans (M.inputAt pk) (blank M see) P none) s)).support, ¬ r.1 := by
  induction l with
  | nil => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact id
  | cons g l ih =>
    rw [last]
    split
    · exact ih
    show ∀ r ∈ (fixed t (Prog.serve _ (tail C g (last pk C l) (M.block _ (t (.inl (M.inputAt pk g.1))))) s)).support, _
    unfold tail
    split
    · exact serve_leaves (P := fun a : Prop => ¬ a) (p := .ask _ fun _ => .ret False) (fun _ => id) _ t s
    · exact ih
variable (t : Table (Two V RG)) (P : Equiv.Perm M.X) (k : M.Key × A) (c : M.X)
def hx (x : M.In) : M.X := M.block _ (t (.inl (M.inputAt pk x)))
def Right (e : M.In × M.X × M.X) : Prop := e.2.1 = hx (pk := pk) t e.1 ∧ e.2.2 = P (e.2.1 + M.inn k.1) + M.out k.1
structure Inv (l : (M.probed see).Log) (C : Cache M) (s : St M No (Saw M Seen)) : Prop where
  (c : ∀ e ∈ C, Right (pk := pk) t P k e) (s' : ∀ e ∈ s.1, Right (pk := pk) t P k e)
  (same : ∀ x, (∃ e ∈ C, e.1 = x) ↔ ∃ e ∈ s.1, e.1 = x) (log : ∀ x, (∃ e ∈ C, e.1 = x) → ∃ r, ⟨.output x, r⟩ ∈ l)
variable {t P k c}
theorem Inv.points {l C s} (i : Inv see (pk := pk) t P k l C s) (h) (n : ¬ ∃ e ∈ C, e.2.1 = h) : ∀ e ∈ s.1, e.2.1 ≠ h := fun e he z => by
  obtain ⟨e', m, x⟩ := (i.same e.1).2 ⟨e, he, rfl⟩
  exact n ⟨e', m, by rw [(i.c _ m).1, x, ← (i.s' _ he).1, z]⟩
theorem coupled (far : ∀ x, hx (pk := pk) t x ≠ c) (p : Prog _ (Two M.Ans (M.probed see).Reply) (List (M.In × M.X))) (l C s)
    (i : Inv see (pk := pk) t P k l C s) :
    mean (fixed (join t (both P)) (p.serve (M.probed see).host (pk, k, l) >>= fun r => (M.probed see).predicts g r.1 r.2)) ind ≤
      mean (fixed t ((p.serve (wrap see pk) C >>= fun r => last pk r.2 (r.1.take g)).serve (mid M see pk c P true k) s))
        fun r => ind (r.1 ∨ ¬ (r.2.1.map (·.2.1)).Nodup) := by
  induction p generalizing l C s with
  | ret w =>
    have e : fixed (join t (both P)) ((M.probed see).predicts g w (pk, k, l)) = .pure (∃ a ∈ w.take g,
        System.Fresh l a.1 ∧ some (P (hx (pk := pk) t a.1 + M.inn k.1) + M.out k.1) = some a.2) := Math.fixed_anyOf _ _ _ _ fun _ _ => rfl
    refine (congrArg (mean · ind) e).le.trans ((mean_pure ..).le.trans ?_)
    show _ ≤ mean (fixed t ((last pk C (w.take g)).serve _ s)) _
    induction w.take g with
    | nil => simp
    | cons a u ih =>
      rw [last]
      split
      · next m =>
        refine le_trans (ind_mono ?_) ih
        rintro ⟨b, hb, f⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨r, hr⟩ := i.log _ m; exact (f.1.2 r hr).elim
        · exact ⟨b, hb, f⟩
      next m =>
      show _ ≤ mean (fixed t (Prog.serve _ (tail C a (last pk C u) (hx (pk := pk) t a.1)) s)) _
      unfold tail
      split
      · next o =>
        obtain ⟨e, he, o⟩ := o
        obtain ⟨e', he', x⟩ := (i.same e.1).1 ⟨e, he, rfl⟩
        have f : s.1.find? (·.1 = a.1) = none := List.find?_eq_none.2 fun y hy z => m ((i.same _).2 ⟨y, hy, by simpa using z⟩)
        simp only [Prog.serve, mid, below, owner, f]
        refine (ind_le_one _).trans (le_trans ?_ (mean_pure ..).ge)
        refine (ind_pos (.inr fun nd => ?_)).ge
        simp only [List.map_append, List.nodup_append, List.map_cons, List.map_nil] at nd
        exact nd.2.2 _ (List.mem_map_of_mem he') _ (.head _) (by rw [(i.s' _ he').1, x, ← (i.c _ he).1, o]; rfl)
      · next o =>
        by_cases z : P (hx (pk := pk) t a.1 + M.inn k.1) + M.out k.1 = a.2
        · have : decide (true ∧ hx (pk := pk) t a.1 ≠ c ∧ (∀ e ∈ s.1, e.2.1 ≠ hx (pk := pk) t a.1) ∧
              P (hx (pk := pk) t a.1 + M.inn k.1) + M.out k.1 = a.2) = true := decide_eq_true ⟨rfl, far _, i.points see _ o, z⟩
          refine (ind_le_one _).trans ?_
          show _ ≤ mean (fixed t (Prog.serve _ (bif decide _ then _ else _) s)) _
          erw [this]
          exact le_trans (by exact (ind_pos (.inl trivial)).ge) (mean_pure ..).ge
        · show _ ≤ mean (fixed t (Prog.serve _ (bif decide _ then _ else _) s)) _
          erw [decide_eq_false fun y : true ∧ _ ∧ _ ∧ _ => z y.2.2.2]
          refine le_trans (ind_mono ?_) ih
          rintro ⟨b, hb, f⟩
          rcases List.mem_cons.1 hb with rfl | hb
          exacts [(z (Option.some.inj f.2)).elim, ⟨b, hb, f⟩]
  | draw d f ih => exact (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b l C s i).trans (mean_bind ..).ge)
  | ask x f ih =>
    rcases x with (z | x) | x | a | p | a
    iterate 2 exact ih _ l C s i
    · let y := P (hx (pk := pk) t x + M.inn k.1) + M.out k.1
      have key (s') (i' : ∀ e ∈ s'.1, Right (pk := pk) t P k e) (sm : ∀ z, (∃ e ∈ s'.1, e.1 = z) ↔ x = z ∨ ∃ e ∈ s.1, e.1 = z) :=
        ih (some y) (⟨.output x, some y⟩ :: l) ((x, hx (pk := pk) t x, y) :: C) s' ⟨List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, i.c⟩, i',
          fun z => by rw [sm, ← i.same]; simp, fun z h => by
            rcases (List.exists_mem_cons_iff ..).1 h with rfl | h
            exacts [⟨_, .head _⟩, (i.log z h).imp fun _ => .tail _]⟩
      refine le_trans (le_of_eq rfl) ?_
      show _ ≤ mean (fixed t (below M nans (M.inputAt pk) (blank M see) P (some k.1) (.inr (.output x)) s >>= _)) _
      simp only [below, owner]
      split
      · next e he =>
        have e1 : e.1 = x := by simpa using List.find?_some he
        have m := List.mem_of_find?_eq_some he
        have e2 : e.2.2 = y := by rw [(i.s' e m).2, (i.s' e m).1, e1]
        rw [e2]
        exact key (s.1, _) i.s' fun z => ⟨.inr, fun h => h.elim (fun h => ⟨e, m, e1.trans h⟩) id⟩
      · exact key (s.1 ++ [(x, _, _)], _) (fun e he => (List.mem_append.1 he).elim (i.s' e) fun h => by
          rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩) fun z => by simp [or_comm, or_and_right, exists_or]
    · exact a.elim
    · exact ih _ l C s i
    · refine le_trans (le_of_eq rfl) ((ih (decide (P (hx (pk := pk) t a.1 + M.inn k.1) + M.out k.1 = a.2)) l C s i).trans (le_of_eq ?_))
      show _ = mean (fixed t (Prog.serve _ ((((·, C) <$> Option.elim (C.find? (·.2.1 = hx (pk := pk) t a.1)) _ _) >>= _) >>= _) s)) _
      rcases e : C.find? _ with _ | y
      · have o := i.points see (hx (pk := pk) t a.1) fun ⟨y, hy, z⟩ => by simpa [z] using List.find?_eq_none.1 e y hy
        rw [show decide (P (hx (pk := pk) t a.1 + M.inn k.1) + M.out k.1 = a.2) = decide (true ∧ hx (pk := pk) t a.1 ≠ c ∧
          (∀ e ∈ s.1, e.2.1 ≠ hx (pk := pk) t a.1) ∧ P (hx (pk := pk) t a.1 + M.inn k.1) + M.out k.1 = a.2) from
          decide_eq_decide.2 ⟨fun z => ⟨rfl, far _, o, z⟩, fun z => z.2.2.2⟩]
        rfl
      · have e1 : y.2.1 = hx (pk := pk) t a.1 := by simpa using List.find?_some e
        rw [← e1, ← (i.c y (List.mem_of_find?_eq_some e)).2]; rfl
end Vrf.Symmetric.Ideal.Predict
