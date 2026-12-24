import Vrf.Ring.Proof.BlocksOwner
/-! # The honest members' games on the code's calls -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Nizk Vrf.Math
variable {W : Ideal.World} {K X M V Y T α γ σ Q : Type} {R : Q → Type}
namespace Scheme
variable {S : Scheme W K X M V} {β : Blocks S.RZ} {tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T} (h : β.Exact S.ν)
  (ht : ∀ s π, NoDraw (tag s π)) (hi : ∀ s, NoDraw (S.inst s).prog)
  (ω : W.Ω) (g : (z : S.Z) → S.RZ z) (x : (b : β.B) → β.E b) {U : ℕ} (k : Fin U → K) (pk : Fin U → V)
def flatMember (S : Scheme W K X M V) (ω) (t : (z : S.Z) → S.RZ z) (k : Fin U → K) (pk : Fin U → V) (c : S.Ask U) :=
  onTable (join (W.g ω) t) (S.member k pk c)
theorem base_member (S : Scheme W K X M V) (t) (p : S.Base α) : (S.base p).via (flatMember S ω t k pk) = onTable (join (W.g ω) t) p := by
  rw [base, via_via, onTable]; congr 1; funext c; cases c <;> rfl
theorem flat_up_val {p : Prog W.Z W.R α} (n : NoDraw p) : onTable (join (W.g ω) g) (up p) = pure (Vole.val (W.g ω) p) := by
  rw [← flat_val _ n, onTable, up, via_via]; rfl
include h ht hi
theorem ask_member (c : (S.recut β tag).Ask U) : ((S.recutAsk β tag c).via (Keeps.plug x)).via (flatMember S ω g k pk) =
    flatMember (S.recut β tag) ω (β.table g x) k pk c := by
  cases c with
  | world z => rfl
  | hash y =>
    have := serve_back h g x (k := fun c (s : Unit) => (·, s) <$> flatMember S ω g k pk c)
      (j := fun z => call (R := Ask.Reply S) (.hash z)) (fun _ _ => rfl) y ()
    rw [serve_still] at this
    have := congrArg (Prod.fst <$> ·) this
    simp only [Functor.map_map, id_map'] at this
    exact this
  | value i y => rw [recutAsk, Keeps.up_plug, via_call]; exact (flat_up ω g _ _).symm
  | prove i root p y m =>
    rw [recutAsk, Keeps.up_plug, via_bind, via_call]
    simp only [flatMember, member, onTable, via_bind, LawfulMonad.bind_assoc]
    rw [show Prog.via (fun c => pure (join (W.g ω) (β.table g x) c)) (up _) = _ from flat_up ω g _ _]
    refine congrArg _ (funext fun b => ?_)
    split
    · simp only [via_bind, via_map, prove, LawfulMonad.bind_assoc, _root_.map_bind, bind_map_left]
      rw [show Prog.via (fun c => pure (join (W.g ω) (β.table g x) c)) (up _) = _ from flat_up ω g _ _]
      refine congrArg _ (funext fun v => ?_)
      rw [show Prog.via (fun c => pure (join (W.g ω) (β.table g x) c)) (up _) = _ from flat_up ω g _ _,
        show Prog.via _ (up (S.inst _).prog) = _ from flat_up_val ω g (hi _), flat_up_val ω g (hi _), pure_bind, pure_bind,
        show Prog.via (fun c => pure (join (W.g ω) (β.table g x) c)) (up _) = _ from flat_up ω g _ _]
      refine congrArg _ (funext fun w => ?_)
      rw [← via_bind β.run, show Prog.via (fun c => pure (join (W.g ω) (β.table g x) c)) (own _) = _ from flat_run h ω g x _,
        own_bind, onTable, via_bind, _root_.map_bind]
      refine congrArg _ (funext fun π => ?_)
      cases π with
      | none => rfl
      | some π =>
        simp only [via_bind, via_map, Option.elim, own_map, Functor.map_map]
        rw [show Prog.via _ (S.base _) = _ from base_member ω k pk S g _, flat_up_val ω g (hi _), pure_bind,
          show Prog.via _ (S.base _) = _ from base_member ω k pk S g _, onTable]
    · rfl
theorem via_member (A : (S.recut β tag).Asks U α) : ((A.via (S.recutAsk β tag)).via (Keeps.plug x)).via (flatMember S ω g k pk) =
    A.via (flatMember (S.recut β tag) ω (β.table g x) k pk) := by
  rw [via_via _ _ A, via_via _ _ A]; exact congrArg A.via (funext (ask_member h ht hi ω g x k pk))
omit ht hi
theorem recut_real_le [Fintype K] [Nonempty K] [∀ z, Countable (S.RZ z)] {A' : (S.recut β tag).Attacker U Prop} {A : S.Attacker U Prop}
    {P : (Fin U → V) → ((b : β.B) → β.E b) → S.Asks U Prop} (c : ∀ pk, Keeps (fun b => unif (β.E b)) (A pk) (P pk)) :
    ((∀ ω g x k pk, Twin (· → ·) ((A' pk).via (flatMember _ ω (β.table g x) k pk)) ((P pk x).via (flatMember S ω g k pk))) →
      (S.recut β tag).real A' ≤ S.real A) ∧
    ((∀ ω g x k pk, Twin (· → ·) ((P pk x).via (flatMember S ω g k pk)) ((A' pk).via (flatMember _ ω (β.table g x) k pk))) →
      S.real A ≤ (S.recut β tag).real A') := by
  have a := recut_pr (tag := tag) h (p' := fun _ => sample (unif (Fin U → K)) >>= fun k => each U (fun i => up (S.F (k i) none).prog) >>=
    fun pk => (A' pk).via ((S.recut β tag).member k pk)) fun ω => Keeps.before (sample (unif (Fin U → K))) fun k =>
      Keeps.before (each U fun i => up (S.F (k i) none).prog) fun pk => (c pk).via (S.member k pk)
  have e : ∀ ω g x (k : Fin U → K), onTable (join (W.g ω) (β.table g x)) (each U fun i => up (S.F (k i) none).prog) =
      onTable (join (W.g ω) g) (each U fun i => up (S.F (k i) none).prog) := fun ω g x k => by
    rw [onTable, onTable, via_each, via_each]; exact congrArg _ (funext fun i => flat_up ω g _ _)
  refine ⟨fun i => a.1 fun ω g x => .draw _ fun k => ?_, fun i => a.2 fun ω g x => .draw _ fun k => ?_⟩
  · show Twin _ (onTable _ (each .. >>= _)) (onTable _ (each .. >>= _))
    rw [onTable, onTable, via_bind, via_bind]
    exact (e ω g x k ▸ Twin.refl _ : Twin Eq (onTable _ _) (onTable _ _)).bind fun pk _ e => e ▸ by rw [via_via, via_via]; exact i ω g x k pk
  · show Twin _ (onTable _ (each .. >>= _)) (onTable _ (each .. >>= _))
    rw [onTable, onTable, via_bind, via_bind]
    exact (e ω g x k ▸ Twin.refl _ : Twin Eq (onTable _ _) (onTable _ _)).bind fun pk _ e => e ▸ by rw [via_via, via_via]; exact i ω g x k pk
include ht hi
theorem recut_real_eq [Fintype K] [Nonempty K] [∀ z, Countable (S.RZ z)] (A : (S.recut β tag).Attacker U Prop) :
    (S.recut β tag).real A = S.real (S.recutAttacker β tag A) := by
  have := recut_real_le h (A' := A) (A := S.recutAttacker β tag A) fun pk => Keeps.base _
  exact le_antisymm (this.1 fun ω g x k pk => via_member h ht hi ω g x k pk _ ▸ (Twin.refl _).mono fun _ _ e => e ▸ id)
    (this.2 fun ω g x k pk => via_member h ht hi ω g x k pk _ ▸ (Twin.refl _).mono fun _ _ e => e ▸ id)
omit h ht hi
theorem noting_quiet {p : S.Asks U α} (c : p.Calls Ask.onProve 0) (l) :
    (up p : S.Forges U Y α).serve S.noting l = (·, l) <$> up p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b (c b))
  | ask z f ih =>
    cases z with
    | prove => exact absurd c.1 (by simp [Ask.onProve])
    | _ => exact congrArg _ (funext fun b => ih b (c.2 b))
theorem base_quiet (p : S.Base α) : (S.base p : S.Asks U α).Calls Ask.onProve 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (fun c => by cases c <;> exact .call_zero rfl _) (.none p 0)
def noteCut (l : List S.St) : (c : (S.recut β tag).Ask U) → c.Reply _ → List S.St
  | .prove _ root _ x m, r => r.elim l fun r => ⟨root, x, m, r.1⟩ :: l
  | _, _ => l
theorem calls_plug {o : Q → Bool} {p : Prog (Q ⊕ β.B) (Two R β.E) α} {n} (c : p.Calls (Sum.elim o fun _ => false) n) :
    (p.via (Keeps.plug x)).Calls o n :=
  one_mul n ▸ Prog.Calls.via (fun c => by cases c; exacts [(Prog.Calls.call _).mono (by simp), trivial]) c
include h
theorem noting_ask (c : (S.recut β tag).Ask U) (l) : (up ((S.recutAsk β tag c).via (Keeps.plug x)) : S.Forges U Y _).serve S.noting l =
    (fun r => (r, noteCut l c r)) <$> up ((S.recutAsk β tag c).via (Keeps.plug x)) := by
  cases c with
  | world z => rfl
  | hash y => exact noting_quiet (calls_plug x (calls_backBy h (j := fun z => call (R := Ask.Reply S) (.hash z)) (k := 0)
      (fun _ => .call_zero rfl _) y le_rfl)) l
  | value i y => rfl
  | prove i root p y m =>
    rw [recutAsk, Keeps.up_plug]
    refine congrArg (Prog.ask _) (funext fun r => ?_)
    rcases r with _ | ⟨v, _ | π⟩
    iterate 2 rfl
    refine (noting_quiet ((base_quiet _).bind (b := 0) fun _ => (base_quiet _).map) _).trans ?_
    show _ = _ <$> up (S.base _ >>= _)
    simp only [up, via_bind, via_map, _root_.map_bind, Functor.map_map]; rfl
include ht hi
theorem forger_member (A : (S.recut β tag).Forges U Y α) [Fintype Y] [Nonempty Y] (l t) :
    ((((A.via (S.recutForges β tag)).via (Keeps.plug x)).serve S.noting l).serve (keeps fun _ => unif Y) t).via (flatMember S ω g k pk) =
    ((A.serve (S.recut β tag).noting l).serve (keeps fun _ => unif Y) t).via (flatMember _ ω (β.table g x) k pk) := by
  rw [via_via, serve_via, serve_serve_pair, serve_serve_pair, via_map, via_map, via_serve, via_serve]
  congr 2; funext c u
  rcases c with c | p
  · have a : (S.recutForges (Y := Y) β tag (.inl c)).via (Keeps.plug x) = up ((S.recutAsk β tag c).via (Keeps.plug x)) := by
      rw [recutForges, via_via, up, via_via]; congr 1; funext c; cases c <;> rfl
    have b : (S.recut β tag).noting (Y := Y) (.inl c) u.1 = (fun r => (r, noteCut u.1 c r)) <$> up (call c) := by cases c <;> rfl
    rw [a, b, noting_ask h]
    simp only [serve_map, Keeps.up_keeps, via_map, ask_member h ht hi, via_call]
  · simp only [recutForges, Keeps.up_plug, serve_call, noting, serve_map, via_map, keeps]
    cases u.2 p <;> rfl
theorem forge_le [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [∀ z, Countable (S.RZ z)] (A : (S.recut β tag).Forger U Y) :
    (S.recut β tag).real (judged _ A) ≤ S.real (S.judged (S.recutForger β tag A)) := by
  refine (recut_real_le h fun pk => ((((((Keeps.base _).map _).serve _ _).after _).serve _ _).map _).after _).1 fun ω g x k pk => ?_
  simp only [judged, claimed, aside, serve_seq, serve_map, via_bind, via_map, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc,
    forger_member h ht hi]
  refine (Twin.refl _).bind fun r _ e => e ▸ ?_
  have v : ∀ {s π} {a : Prop}, Twin (· → ·) (((S.recut β tag).base ((S.recut β tag).verify s π)).via (flatMember _ ω (β.table g x) k pk) >>=
      fun ok => pure (ok = true ∧ a)) ((S.base (S.verify s π.1)).via (flatMember S ω g k pk) >>= fun ok => pure (ok = true ∧ a)) := by
    intro s π a
    rw [base_member, base_member]
    exact (flat_verify h ω g x ht s π).bind fun _ _ i => .ret (And.imp_left i)
  obtain ⟨⟨f, l⟩, t⟩ := r
  cases f with
  | ring r y m w π =>
    simp only [recutForgery, serve_seq, Keeps.up_keeps, serve_pure, via_bind, via_map, via_pure, bind_map_left, pure_bind,
      LawfulMonad.bind_assoc, base_member, flat_up ω g]
    exact (Twin.refl _).bind fun _ _ e => e ▸ by simpa only [base_member] using v
  | frame s π i y =>
    simp only [recutForgery, serve_seq, Keeps.up_keeps, serve_pure, via_bind, via_map, via_pure, bind_map_left, pure_bind,
      LawfulMonad.bind_assoc, via_call, serve_call]
    refine (flat_up ω g _ _ ▸ Twin.refl _ : Twin Eq (onTable _ (up _)) (onTable _ (up _))).bind fun w _ e => e ▸ ?_
    have q : ∀ p t, (keeps (V := Ask.Reply (S.recut β tag)) (fun _ => unif Y) (.inr p : (S.recut β tag).Ask U ⊕ X × V) t).via
        (flatMember _ ω (β.table g x) k pk) = (keeps (V := Ask.Reply S) (fun _ => unif Y) (.inr p) t).via (flatMember S ω g k pk) :=
      fun p t => by simp only [keeps]; cases t p <;> rfl
    simp only [q]
    exact (Twin.refl _).bind fun _ _ e => e ▸ (Twin.refl _).bind fun _ _ e => e ▸ v
omit ht hi
/-- A bound on the calls counted by `o` that serve one call `c`: the call itself for the world or a value, `2 b` for a hash, and the call itself and `i + j` more for a proof. -/
theorem calls_recutAsk {o : S.Ask U → Bool} {i j : ℕ} (ci : ∀ s, (S.inst s).prog.Calls (fun z => o (.world z)) i)
    (cj : ∀ s π, (tag s π).Calls (fun z => o (.hash z)) j) {b : ℕ} (hb : ∀ z, (o (.hash z)).toNat ≤ b) (c : (S.recut β tag).Ask U) {n : ℕ}
    (l : (match c with
      | .world z => (o (.world z)).toNat | .hash _ => b * 2 | .value i x => (o (.value i x)).toNat
      | .prove m r p x y => (o (.prove m r p x y)).toNat + (i + j)) ≤ n) :
    (S.recutAsk β tag c).Calls (Sum.elim o fun _ => false) n := by
  have base : ∀ {α} {p : S.Base α} {n}, p.Calls (Sum.elim (fun z => o (.world z)) fun z => o (.hash z)) n → (S.base p : S.Asks U α).Calls o n :=
    fun {_ _ n} c => one_mul n ▸ Prog.Calls.via (fun z => by cases z <;> exact (Prog.Calls.call _).mono (one_mul _).ge) c
  cases c with
  | world z => exact calls_lifted ((Prog.Calls.call _).mono l)
  | hash y => exact calls_backBy h (j := fun z => call (R := Ask.Reply S) (.hash z)) (fun z => (Prog.Calls.call _).mono (hb z)) y l
  | value m y => exact calls_lifted ((Prog.Calls.call _).mono l)
  | prove m r p y z =>
    refine calls_lifted (((Prog.Calls.call _).bind (b := i + j) fun a => ?_).mono l)
    rcases a with _ | ⟨v, _ | π⟩
    iterate 2 trivial
    exact (base (calls_lifted (ci _))).bind fun _ =>
      (base (one_mul j ▸ Prog.Calls.via (fun z => (Prog.Calls.call _).mono (one_mul _).ge) (cj ..))).map
omit h in
theorem calls_sum {Q' : Type} {R' : Q' → Type} {o o' : Q → Bool} {t : Q' → Bool} {g : (c : Q) → Prog Q' R' (R c)} {a b m n} {p : Prog Q R α}
    (e : ∀ c, (g c).Calls t (a * (o c).toNat + b * (o' c).toNat)) (c : p.Calls o m) (c' : p.Calls o' n) : (p.via g).Calls t (a * m + b * n) := by
  have := Prog.Calls.serve_sum (Finset.univ : Finset Bool) (fun i => if i then o else o') (fun i => if i then a else b)
    (h := fun c (s : Unit) => (·, s) <$> g c) (fun c _ => by simpa using (e c).map) (p := p) (m := fun i => if i then m else n)
    (by rintro (_ | _) - <;> assumption) ()
  rw [serve_still] at this
  simpa using this.of_map
theorem ask_costs {o : W.Z → Bool} {i j : ℕ} (ci : ∀ s, (S.inst s).prog.Calls o i) (cj : ∀ s π, (tag s π).Calls (fun _ => true) j)
    (c : (S.recut β tag).Ask U) :
    (S.recutAsk β tag c).Calls (Sum.elim (Ask.onWorld o) fun _ => false) (1 * (c.onWorld o).toNat + i * c.onProve.toNat) ∧
    (S.recutAsk β tag c).Calls (Sum.elim Ask.onHash fun _ => false) (2 * c.onHash.toNat + j * c.onProve.toNat) ∧
    (S.recutAsk β tag c).Calls (Sum.elim Ask.onValue fun _ => false) (1 * c.onValue.toNat) ∧
    (S.recutAsk β tag c).Calls (Sum.elim Ask.onProve fun _ => false) (1 * c.onProve.toNat) := by
  refine ⟨calls_recutAsk h (j := 0) (b := 0) ci (fun _ _ => .none ..) (fun _ => le_rfl) c ?_,
    calls_recutAsk h (i := 0) (b := 1) (fun _ => .none ..) cj (fun _ => le_rfl) c ?_,
    calls_recutAsk h (i := 0) (j := 0) (b := 0) (fun _ => .none ..) (fun _ _ => .none ..) (fun _ => le_rfl) c ?_,
    calls_recutAsk h (i := 0) (j := 0) (b := 0) (fun _ => .none ..) (fun _ _ => .none ..) (fun _ => le_rfl) c ?_⟩ <;>
  cases c <;> simp [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve]
omit h in
theorem calls_forges {o : S.Ask U → Bool} {b : Bool} {c : (S.recut β tag).Ask U} {n}
    (e : (S.recutAsk β tag c).Calls (Sum.elim o fun _ => false) n) :
    (S.recutForges (Y := Y) β tag (.inl c)).Calls (Sum.elim (Sum.elim o fun _ => b) fun _ => false) n :=
  one_mul n ▸ Prog.Calls.via (fun z => by cases z; exacts [(Prog.Calls.call _).mono (one_mul _).ge, .call_zero rfl _]) e
end Scheme
open Scheme in
theorem recutHonest : RecutHonest := fun W K X M V Y T _ _ _ _ S β tag U _ h ht hi => by
  refine ⟨recut_real_eq h ht hi, forge_le h ht hi, fun o i k a hh v n ci cj => ⟨fun A f => ?_, fun A q f => ?_⟩⟩
  · have e := ask_costs (U := U) h ci cj
    exact ⟨fun pk => calls_spare (one_mul a ▸ calls_sum (fun c => (e c).1) (f.world pk) (f.prove pk)),
      fun pk => calls_spare (calls_sum (fun c => (e c).2.1) (f.hash pk) (f.prove pk)),
      fun pk => calls_spare (one_mul v ▸ Prog.Calls.via (fun c => (e c).2.2.1) (f.value pk)),
      fun pk => calls_spare (one_mul n ▸ Prog.Calls.via (fun c => (e c).2.2.2) (f.prove pk))⟩
  · have e := ask_costs (U := U) h ci cj
    refine ⟨fun pk => .map (calls_spare (one_mul a ▸ calls_sum (fun c => ?_) (f.world pk) (f.prove pk))),
      fun pk => .map (calls_spare (calls_sum (fun c => ?_) (f.hash pk) (f.prove pk))),
      fun pk => .map (calls_spare (one_mul v ▸ Prog.Calls.via (fun c => ?_) (f.value pk))),
      fun pk => .map (calls_spare (one_mul n ▸ Prog.Calls.via (fun c => ?_) (f.prove pk))),
      fun pk => .map (calls_spare (one_mul q ▸ Prog.Calls.via (fun c => ?_) (f.out pk)))⟩ <;> rcases c with c | p
    exacts [calls_forges (e c).1, .call_zero rfl _, calls_forges (e c).2.1, .call_zero rfl _, calls_forges (e c).2.2.1, .call_zero rfl _,
      calls_forges (e c).2.2.2, .call_zero rfl _,
      (calls_forges (o := fun _ => false) (b := true) ((Prog.Calls.none _ 0).of_le (by rintro (_ | _) <;> exact id))).of_le
        (by rintro ((_ | _) | _) <;> exact id), .call_one _]
end Vrf.Ring
