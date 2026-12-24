import Vrf.Ring.Quantum.Statement.Honest
import Vrf.Qrom.Played
import Vrf.Qrom.Counted
import Common.Tools.Calls
/-! # The reductions of parts 3 and 4 keep the attacker's counts -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
section General
variable {I Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {a o m : Q → Bool} {a' o' : G → Bool}
theorem toNat_le {b b' : Bool} (h : b → b') : b.toNat ≤ b'.toNat := by cases b <;> cases b' <;> simp_all
theorem reads_mark {f : Prog Q R β} {j} (u : Reads a o f j) (hm : ∀ x, m x → o x) : Reads a m f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih => exact ⟨u.1, (toNat_le (hm x)).trans u.2.1, fun r => (ih r (u.2.2 r)).mono (by have := toNat_le (hm x); omega)⟩
theorem played_mark {j q d h} {p : I → Prog Q R α} (c : Played a o j q d h p) (hm : ∀ x, m x → o x) : Played a m j q d h p :=
  let ⟨A, u, e⟩ := c; ⟨A, ⟨u.1, fun i => (caps_mark (u.2 i) hm).mono (fun _ v => reads_mark v hm) le_rfl le_rfl le_rfl⟩, e⟩
theorem calls_mark {p : Prog Q R α} {n} (u : Law.Calls o p n) (hm : ∀ x, m x → o x) : Law.Calls m p n := by
  induction p generalizing n with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨(toNat_le (hm x)).trans u.1, fun r => Law.calls_mono (ih r (u.2 r)) (by have := toNat_le (hm x); omega)⟩
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := (Prog.Calls.none p 0).law
theorem calls_via_one {p : Prog Q R α} {n} {r : (x : Q) → Prog G RG (R x)} (u : Law.Calls o p n)
    (hr : ∀ x, Law.Calls o' (r x) (o x).toNat) : Law.Calls o' (p.via r) n := by
  simpa using Hop.calls_via (k := 1) u (by simpa using hr)
theorem calls_via_zero {p : Prog Q R α} {r : (x : Q) → Prog G RG (R x)} (hr : ∀ x, Law.Calls o' (r x) 0) : Law.Calls o' (p.via r) 0 :=
  calls_via_one (calls_none p) hr
theorem own_of {h : (x : Q) → σ → Prog G RG (R x × σ)} {c : ℕ} (hh : ∀ x s, ¬ a x → Law.Calls o' (h x s) (c * (m x).toNat))
    {p : Prog Q R α} {n} (u : Law.Calls m p n) (s) : Law.Own a o' h p s (c * n) := by
  induction p generalizing n s with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) s
  | ask x k ih =>
    unfold Law.Own; split_ifs with hx
    · exact fun r => (ih r (u.2 r) s).mono (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    · exact Law.spends_of_calls (hh x s hx) (Nat.mul_le_mul_left _ u.1) fun r k l => (ih r.1 (u.2 r.1) r.2).mono
        (by rw [Nat.mul_sub]; exact l)
theorem calls_serve {h : (x : Q) → σ → Prog G RG (R x × σ)} {c : ℕ} (hh : ∀ x s, Law.Calls o' (h x s) (c * (m x).toNat))
    {p : Prog Q R α} {n} (u : Law.Calls m p n) (s) : Law.Calls o' (p.serve h s) (c * n) := by
  induction p generalizing n s with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) s
  | ask x k ih =>
    refine Hop.calls_le (p := h x s) (hh x s) (fun y => ih y.1 (u.2 y.1) y.2) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' u.1]
theorem reads_via {f : Prog Q R β} {j k} (u : Reads a o f j) {r : (x : Q) → Prog G RG (R x)}
    (hr : ∀ x, Reads a' o' (r x) (if o x then k else 0)) : Reads a' o' (f.via r) (j * k) := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x g ih =>
    refine ((hr x).bind fun y => ih y (u.2.2 y)).mono ?_
    have := u.2.1
    cases hx : o x <;> simp only [hx] at this ⊢
    · simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' this
      simp [Nat.add_mul, Nat.add_comm]
theorem reads_of {f : Prog Q R β} {j} (n : NoDraw f) (u : f.Calls o j) : Reads all o f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact n
  | ask x g ih => exact ⟨rfl, u.1, fun y => ih y (n y) (u.2 y)⟩
theorem reads_call {x : Q} {j} (h : a x) (l : (o x).toNat ≤ j) : Reads a o (call x : Prog Q R _) j := ⟨h, l, fun _ => trivial⟩
theorem nonempty_of [∀ x, Nonempty (R x)] : Prog Q R α → Nonempty α
  | .ret a => ⟨a⟩
  | .draw p k => nonempty_of (k p.support_nonempty.some)
  | .ask _ k => nonempty_of (k (Classical.arbitrary _))
end General

variable {W : Ideal.World} {K X M V Y α β Q : Type} {R : Q → Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed)
  [Fintype K] [Nonempty K]
instance [Nonempty Y] (c : L.Call' Y U) : Nonempty (L.Reply c) := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  exacts [⟨W.g W.μ.support_nonempty.some z⟩, ⟨(S.ν z).support_nonempty.some⟩, ‹Nonempty Y›, ⟨none⟩, ⟨none⟩, ⟨none⟩]
/-- The marked calls that the parts make. -/
structure Pays (B : S.Back U Y R) (o : W.Z → Bool) (o' : Q → Bool) (r t v₀ v e c : ℕ) : Prop where
  root : ∀ g, (S.T.root g).prog.Calls o r
  path : ∀ l v, (L.path l v).prog.Calls o t
  start : Law.Calls o' B.start 0
  world : ∀ u z, Law.Calls o' (B.oracle u (.inl (.inl z))) (o z).toNat
  key : ∀ u i, Law.Calls o' (B.value u (i, none)) v₀
  value : ∀ u i x, Law.Calls o' (B.value u (i, some x)) v
  out : ∀ u a, Law.Calls o' (B.oracle u (.inr a)) e
  prove : ∀ i s p u, Law.Calls o' (B.prove i s p u) c
variable {L} {B : S.Back U Y R} {o : W.Z → Bool} {a' o' : Q → Bool} {r t v₀ v e c : ℕ}
theorem Pays.request (P : Pays L B o o' r t v₀ v e c) (x s) :
    Law.Calls o' (L.members B (.inr x) s) (if L.onAct (.inr x) then r + t + v + c else v + e) := by
  rcases x with x | ⟨i, l, x, m, a⟩ | i | p
  · exact Hop.calls_add (P.value ..) fun _ => Law.calls_map.2 (P.out ..)
  · refine Hop.calls_ite ?_ trivial
    cases L.ring l with
    | none => trivial
    | some g =>
      exact Hop.calls_le (calls_via_one (P.root _).law (P.world _)) (fun _ => Hop.calls_add
        (calls_via_one (P.path ..).law (P.world _)) fun _ => Hop.calls_add (P.value ..) fun _ => Law.calls_map.2 (P.prove ..))
        (by simp [Listed.onAct]; omega)
  · trivial
theorem Pays.counted [Nonempty V] [Nonempty Y] (P : Pays L B o o' r t v₀ v e c) {A : L.Player Y U α} {m m' : L.Call' Y U → Bool} {k q d h n w : ℕ}
    (played : Played Sum.isLeft m 1 q d h A)
    (rd : ∀ u x, Reads a' o' (B.oracle u x) (if m (.inl x) then k else 0)) (hA : ∀ pk, Law.Calls m' (A pk) n)
    (le : ∀ x, (if L.onAct (Y := Y) (U := U) (.inr x) then r + t + v + c else v + e) ≤ w * (m' (.inr x)).toNat) :
    Counted a' o' k q d (U * v₀ + w * n + k * h) (L.plays B A) := by
  have := nonempty_of (A fun _ => Classical.arbitrary V)
  have := around _ Unit _ _ α α _ _ A ⟨_, fun _ => B.start >>= fun u => (fun pk => (pk, pk, u)) <$> each U fun i => B.value u (i, none),
    L.members B, fun a _ => pure a⟩ _ _ a' o' 1 q d h k (U * v₀) (w * n) 0 played
    (by rintro (x | x) s hx; exacts [⟨_, rd _ x, rfl⟩, nomatch hx])
    (fun _ => Law.spends_of_calls (Hop.calls_le P.start (fun u => Law.calls_map.2 (Hop.calls_each fun _ => P.key ..)) (by omega)) le_rfl
      fun y _ _ => own_of (by
        rintro (x | x) s hx
        exacts [(hx rfl).elim, Law.calls_mono (P.request x s) (le x)]) (hA y.1) _) fun _ _ => trivial
  rw [one_mul] at this
  refine ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 () |>.same (.of_eq ?_)
  simp only [Listed.plays, Quantum.Code.run, bind_pure_comp]
  rw [LawfulMonad.bind_assoc]; simp only [bind_map_left]
theorem Pays.calls (P : Pays L B o o' r t v₀ v e c) {A : L.Player Y U α} {m' : L.Call' Y U → Bool} {n w : ℕ}
    (free : ∀ u x, Law.Calls o' (B.oracle u x) 0) (hA : ∀ pk, Law.Calls m' (A pk) n)
    (le : ∀ x, (if L.onAct (Y := Y) (U := U) (.inr x) then r + t + v + c else v + e) ≤ w * (m' (.inr x)).toNat) :
    Law.Calls o' (L.plays B A) (U * v₀ + w * n) :=
  Hop.calls_le P.start (fun u => Hop.calls_add (Hop.calls_each fun _ => P.key ..) fun pk => Law.calls_map.2 (calls_serve (by
    rintro (x | x) s
    exacts [Law.calls_map.2 (Law.calls_mono (free ..) (Nat.zero_le _)), Law.calls_mono (P.request x s) (le x)]) (hA pk) _)) (by omega)
theorem Pays.free (L : S.Listed) (start : Law.Calls o' B.start 0) (world : ∀ u z, Law.Calls o' (B.oracle u (.inl (.inl z))) 0)
    (key : ∀ u i, Law.Calls o' (B.value u (i, none)) v₀) (value : ∀ u i x, Law.Calls o' (B.value u (i, some x)) v)
    (out : ∀ u a, Law.Calls o' (B.oracle u (.inr a)) e)
    (prove : ∀ i s p u, Law.Calls o' (B.prove i s p u) c) : Pays L B (fun _ => false) o' 0 0 v₀ v e c :=
  ⟨fun _ => .none .., fun _ _ => .none .., start, world, key, value, out, prove⟩

/-! ## The asker and the liar -/
variable (L) {q d h n : ℕ}
theorem wants_fits [Nonempty V] [Nonempty Y] {I : Type}
    {B : S.Back U Y (Nizk.Ask.Reply (G := W.Z ⊕ X × V) (S := S.St) (W := I) (Two W.R (Outs X V Y)) S.RZ S.Pf)}
    (orc : ∀ u, B.oracle u = wanted) (start : ∀ o', Law.Calls o' B.start 0)
    (value : ∀ o' : _ → Bool, (∀ g, o' (.other g) = false) → ∀ u x, Law.Calls o' (B.value u x) 0)
    (prove : ∀ (o' : _ → Bool) c, (∀ g, o' (.other g) = false) → (∀ s w, (o' (.prove s w)).toNat ≤ c) → ∀ i s p u, Law.Calls o' (B.prove i s p u) c)
    {A : L.Player Y U α} (pl : Played Sum.isLeft onHash 1 q d h A) (hA : ∀ pk, Law.Calls L.onAct (A pk) n) :
    Wants.Fits S (L.plays B A) q d h n := by
  have P (o' : _ → Bool) (c) (e : ∀ g, o' (.other g) = false) (e' : ∀ s w, (o' (.prove s w)).toNat ≤ c) :=
    Pays.free L (start o') (fun u z => by rw [orc]; exact Hop.calls_call _ (by simp [e])) (fun _ _ => value _ e ..)
      (fun _ _ _ => value _ e ..) (e := 0)
      (fun u z => by rw [orc]; exact Hop.calls_call _ (by simp [e])) (prove o' c e e')
  constructor
  · refine Counted.mono (j := 1) (h := U * 0 + 0 * n + 1 * h) ((P _ 0 (fun _ => rfl) fun _ _ => le_rfl).counted pl
      (fun u x => ?_) hA (by simp)) le_rfl le_rfl le_rfl (by simp)
    rw [orc]; rcases x with (z | z) | a <;> exact reads_call rfl le_rfl
  · refine Law.calls_mono (n := U * 0 + 1 * n) ((P _ 1 (fun _ => rfl) fun _ _ => le_rfl).calls (fun u x => ?_) hA fun x => ?_) (by simp)
    · rw [orc]; rcases x with (z | z) | a <;> exact Hop.calls_call _ le_rfl
    · cases L.onAct (Y := Y) (U := U) (.inr x) <;> simp
theorem asker_fits [Nonempty V] [Nonempty Y] {A : L.Player Y U Prop} (pl : Played Sum.isLeft onHash 1 q d h A)
    (hA : ∀ pk, Law.Calls L.onAct (A pk) n) : (L.asker A).Fits S q d h n :=
  wants_fits L (fun _ => rfl) (fun _ => Hop.calls_sample _) (fun _ e _ _ => calls_via_zero fun _ => Hop.calls_call _ (by simp [e]))
    (fun _ _ e e' _ _ _ _ => Hop.calls_le (calls_via_zero fun _ => Hop.calls_call _ (by simp [e]))
      (fun _ => Law.calls_map.2 (Hop.calls_call _ (e' ..))) (by omega)) pl hA
theorem forger_fits [Fintype X] [Fintype V] [Nonempty V] [Nonempty Y] {A : L.Player Y U α} (c claim)
    (pl : Played Sum.isLeft onHash 1 q d h A) (hA : ∀ pk, Law.Calls L.onAct (A pk) n) : (L.forger c claim A).Fits S q d h n := by
  have := wants_fits L (B := S.lying U Y) (fun _ => rfl) (fun _ => Hop.calls_sample _) (fun _ _ _ _ => trivial)
    (fun _ _ _ e' _ _ _ _ => Law.calls_map.2 (Hop.calls_call _ (e' ..))) pl hA
  have last (o' : Nizk.Ask (W.Z ⊕ X × V) S.Z S.St Unit → Bool) (e : ∀ g, o' (.other g) = false) (a : α) : Law.Calls o'
      ((L.sub (claim a)).elim (pure c) fun u => (fun root => ((⟨root, u.x, u.m, u.v⟩ : S.St), u.π)) <$>
        (S.T.root u.ring).prog.via fun z => wanted (Y := Y) (.inl (.inl z))) 0 := by
    cases L.sub (claim a)
    exacts [trivial, Law.calls_map.2 (calls_via_zero fun _ => Hop.calls_call _ (by simp [e]))]
  exact ⟨this.1.bind (n := 0) (last _ fun _ => rfl), Hop.calls_add (m := 0) this.2 (last _ fun _ => rfl)⟩

/-! ## The teller -/
variable (T : S.Told) {f i w : ℕ}
omit [Fintype K] [Nonempty K] in
theorem world_calls {o' : _ → Bool} (e : ∀ z, o' (.inl (.inl z)) = o z) {p : Prog W.Z W.R α} {n} (u : p.Calls o n) :
    Law.Calls o' (world (S := S) (U := U) (Y := Y) p) n := calls_via_one u.law fun z => Hop.calls_call _ (by rw [e])
omit [Fintype K] [Nonempty K] in
theorem teller_prove_calls {o' : _ → Bool} (e : ∀ z, o' (.inl (.inl z)) = o z) (e' : ∀ z, o' (.inl (.inr z)) = false)
    (inst : ∀ s, (S.inst s).prog.Calls o i) (j s p u) : Law.Calls o' ((T.telling U Y).prove j s p u) i :=
  Hop.calls_add (m := 0) (world_calls e (inst s)) fun _ => Law.calls_map.2 (calls_via_zero fun _ => Hop.calls_call _ (by simp [e']))
omit [Fintype K] [Nonempty K] in
theorem teller_reads (hT : T.Lifts) (plain : S.Plain) (wit : ∀ s k p, (S.wit s k p).prog.Calls o w) (u x) :
    Reads Tell.oracle (onTell o) ((T.telling U Y).oracle u x) (if onBase (E := Empty) o (.inl x) then w + 1 else 0) := by
  rcases x with (z | z) | a
  · refine reads_call rfl ?_
    show (o z).toNat ≤ if o z then _ else _
    cases o z <;> simp
  · refine (reads_via (k := w + 1) (hT u.1 z).1 ?_).mono (by simp [onBase])
    rintro (z | t)
    · exact reads_call rfl le_rfl
    · simp only [tested, Sum.isRight, if_true]
      cases u.2[t.1]? with
      | none => trivial
      | some y =>
        refine ⟨rfl, by simp [onTell, Tell.test], fun ok => ?_⟩
        cases ok
        · trivial
        · have wr (s k p) : Reads Tell.oracle (onTell o) (world (S := S) (U := U) (Y := Y) (S.wit s k p).prog) (w * 1) :=
            reads_via (reads_of (plain.wit ..) (wit ..)) fun z => reads_call rfl (by show (o z).toNat ≤ _; cases o z <;> simp)
          exact ((wr ..).mono (by simp [onTell, Tell.test])).map _
  · exact reads_call rfl le_rfl
variable [Nonempty V] [Nonempty Y] {A : L.Player Y U Prop}
theorem teller_counted (hT : T.Lifts) (plain : S.Plain) (C : S.Costs o f i w r) (path : ∀ l v, (L.path l v).prog.Calls o t)
    (pl : Played Sum.isLeft (onBase o) 1 q d h A) {m'} (hA : ∀ pk, Law.Calls m' (A pk) n) {c}
    (le : ∀ x, (if L.onAct (Y := Y) (U := U) (.inr x) then r + t + i else 0) ≤ c * (m' (.inr x)).toNat) :
    Counted Tell.oracle (onTell o) (w + 1) q d (n * c + (w + 1) * h) (L.teller T A) := by
  exact (Pays.counted (B := T.telling U Y) (v₀ := 0) (v := 0) (e := 0) ⟨C.root, path, trivial,
    fun _ _ => Hop.calls_call _ le_rfl, fun _ _ => Hop.calls_call _ le_rfl, fun _ _ _ => Hop.calls_call _ le_rfl, fun _ _ => Hop.calls_call _ le_rfl,
    teller_prove_calls T (fun _ => rfl) (fun _ => rfl) C.inst⟩ pl (fun u x => by
      have := teller_reads (U := U) (Y := Y) T hT plain C.wit u x
      rcases x with c | c <;> exact this) hA le).mono le_rfl le_rfl le_rfl (by simp [Nat.mul_comm c])
theorem teller_tests (hT : T.Lifts) (plain : S.Plain) (pl : Played Sum.isLeft onHash 1 q d h A) :
    Counted Tell.oracle Tell.test 1 q d h (L.teller T A) := by
  have := teller_counted L T (o := fun _ => false) (c := 0) hT plain (f := 0) (i := 0) (w := 0) (r := 0) (t := 0)
    ⟨fun _ _ => .none .., fun _ => .none .., fun _ _ _ => .none .., fun _ => .none ..⟩ (fun _ _ => .none ..)
    (played_mark pl (by rintro (((z | z) | a) | c) <;> simp [onBase, onHash])) (fun pk => calls_none (A pk)) (by simp)
  convert this using 1
  · funext c; rcases c with (z | z) | c <;> rfl
  · simp
omit [Nonempty V] [Nonempty Y] in
theorem teller_values {m : _ → Bool} (hm : ∀ c, m c → !Tell.oracle c) (key : ∀ i, (m (.inr (.inl (i, none)))).toNat ≤ v₀)
    (hA : Sends Sum.isLeft A n) : Law.Calls m (L.teller T A) (U * v₀ + n) := by
  have free (u x) : Law.Calls m ((T.telling U Y).oracle u x) 0 := by
    refine calls_mark ?_ hm
    rcases x with (z | z) | a
    · exact Hop.calls_call _ le_rfl
    · refine calls_via_zero ?_
      rintro (z | t)
      · exact Hop.calls_call _ le_rfl
      · simp only [tested]
        cases u.2[t.1]? with
        | none => trivial
        | some y =>
          refine ⟨le_rfl, fun ok => ?_⟩
          cases ok
          exacts [trivial, Law.calls_map.2 (world_calls (o := fun _ => false) (fun _ => rfl) (.none ..))]
    · exact Hop.calls_call _ le_rfl
  exact Law.calls_mono ((Pays.free (B := T.telling U Y) L trivial (fun u z => free u _) (fun _ i => Hop.calls_call _ (key i)) (v := 1)
    (fun _ _ _ => Hop.calls_one _) (fun u z => free u _) fun i s p u => calls_mark (teller_prove_calls T (o := fun _ => false) (i := 0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => .none ..) i s p u) hm).calls (w := 1) free hA (by simp)) (by simp)

/-! ## The judge -/
omit [Nonempty V] [Nonempty Y]
theorem noting_calls (m : L.Call' Y U → Bool) (x l) : Law.Calls m (L.noting x l) (1 * (m x).toNat) := by
  rcases x with x | x | x | p
  exacts [Law.calls_map.2 (Hop.calls_call _ (by simp)), Law.calls_map.2 (Hop.calls_call _ (by simp)),
    Law.calls_map.2 (Hop.calls_call _ (by simp)), p.elim]
theorem noted_calls {A : L.Player Y U α} {m : L.Call' Y U → Bool} {last : _ → α × _ → Prog _ (L.Reply (Y := Y) (U := U)) β} {k}
    (hA : ∀ pk, Law.Calls m (A pk) n) (hl : ∀ pk r, Law.Calls m (last pk r) k) (pk) :
    Law.Calls m ((A pk).serve L.noting [] >>= last pk) (n + k) :=
  Hop.calls_le (calls_serve (noting_calls L m) (hA pk) _) (hl pk) (by omega)
theorem noted_played [Nonempty Y] [Nonempty β] {A : L.Player Y U α} {m : L.Call' Y U → Bool}
    {last : _ → α × _ → Prog _ (L.Reply (Y := Y) (U := U)) β} {k} (hm : ∀ c, m (.inr c) = false)
    (pl : Played Sum.isLeft m 1 q d h A) (hl : ∀ pk r, Law.Calls m (last pk r) k) :
    Played Sum.isLeft m 1 q d (h + k) fun pk => (A pk).serve L.noting [] >>= last pk := by
  have := around _ _ _ _ α β _ _ A ⟨(Fin U → V) × _, fun pk => pure (pk, pk, []),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> L.noting x s.2, fun a s => last s.1 (a, s.2)⟩ _ _ Sum.isLeft m 1 q d h 1 0 (0 * 0) k pl
    (by
      rintro (x | x) s hx
      · exact ⟨call (R := L.Reply) (.inl x), reads_call rfl (by cases m (.inl x) <;> simp), Functor.map_map ..⟩
      · exact nomatch hx)
    (fun pk => own_of (m := fun _ => false) (by
      rintro (x | x) s hx
      exacts [(hx rfl).elim, Law.calls_map.2 (by simpa [hm] using noting_calls L m (.inr x) s.2)]) (calls_none _) _) fun _ _ => hl ..
  have u := (plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this
  refine ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (u.2.1 _ id _ fun pk => .of_eq ?_)).2.2 _ _ _ _ (by omega) le_rfl le_rfl (by omega)
  simp only [Quantum.Code.run, pure_bind, id]
  rw [← serve_abs (h := L.noting) (pk, ·) (fun _ _ => rfl), bind_map_left]
abbrev checking (g : (L.vrf Y).Claim) : Prog _ (L.Reply (Y := Y) (U := U)) (Option Y) := up ((L.vrf Y).check g)
theorem check_calls {m : L.Call' Y U → Bool} {b nv : ℕ} (hw : ∀ z, m (.inl (.inl (.inl z))) = o z)
    (hz : ∀ z, (m (.inl (.inl (.inr z)))).toNat ≤ b) (ho : ∀ a, m (.inl (.inr a)) = false)
    (root : ∀ g, (S.T.root g).prog.Calls o r) (inst : ∀ s, (S.inst s).prog.Calls o i) (ver : ∀ s π, Law.Calls all (S.Γ.verify s π) nv) (g) :
    Law.Calls m (checking L g) (r + i + b * nv) := by
  refine calls_via_one (o := m ∘ .inl) ?_ fun _ => Hop.calls_call _ le_rfl
  have up2 {γ : Type} {p : Prog W.Z W.R γ} {n} (u : p.Calls o n) : Law.Calls (fun c => m (.inl (.inl c))) (up p : S.Base γ) n :=
    calls_via_one u.law fun z => Hop.calls_call _ (by rw [hw])
  have up1 {γ : Type} {p : S.Base γ} {n} (u : Law.Calls (fun c => m (.inl (.inl c))) p n) :
      Law.Calls (m ∘ .inl) (up p : Prog _ (S.Hashes Y) γ) n := calls_via_one u fun z => Hop.calls_call _ le_rfl
  simp only [Core.Ring.check]
  split
  · refine Hop.calls_le (up1 (up2 (root _))) (fun _ => Hop.calls_add (m := 0) (up1 (Hop.calls_add (up2 (inst _)) fun _ =>
      Hop.calls_via (k := b) (ver ..) fun z => Hop.calls_call _ (by simpa using hz z))) fun ok => ?_) (by omega)
    exact Hop.calls_ite (Law.calls_map.2 (Hop.calls_call _ (by simp [ho]))) trivial
  · trivial
theorem forging_calls {m : L.Call' Y U → Bool} {k} (u : ∀ g, Law.Calls m (checking L g) k) (g s) :
    Law.Calls m (up ((L.vrf Y).forges (n := U) (c := false) g s) : Prog _ L.Reply _) k := by
  simp only [Core.Ring.forges, up, via_bind]
  exact Hop.calls_add (m := 0) (u g) fun _ => trivial

theorem check_free {nv : ℕ} (ver : ∀ s π, Law.Calls all (S.Γ.verify s π) nv) {m : L.Call' Y U → Bool} {b}
    (hw : ∀ z, m (.inl (.inl (.inl z))) = false) (hz : ∀ z, (m (.inl (.inl (.inr z)))).toNat ≤ b)
    (ho : ∀ a, m (.inl (.inr a)) = false) (g) : Law.Calls m (checking L g) (b * nv) := by
  simpa using check_calls L (o := fun _ => false) (r := 0) (i := 0) hw hz ho (fun _ => .none ..) (fun _ => .none ..) ver g
theorem act_calls {A : L.Player Y U α} (u : Sends Sum.isLeft A n) (pk) : Law.Calls L.onAct (A pk) n :=
  calls_mark (u pk) (by rintro (c | c) <;> simp [Listed.onAct])
theorem forging_fits [Nonempty V] [Nonempty Y] {nv : ℕ} (ver : ∀ s π, Law.Calls all (S.Γ.verify s π) nv) {A : L.Player Y U _}
    (pl : Played Sum.isLeft onHash 1 q d h A) (u : Sends Sum.isLeft A n) : (L.asker (L.forging A)).Fits S q d (h + nv) n :=
  asker_fits L (noted_played L (fun _ => rfl) pl fun _ _ => forging_calls L (by
    simpa using check_free L ver (m := onHash) (b := 1) (fun _ => rfl) (fun _ => le_rfl) fun _ => rfl) ..)
    (noted_calls L (k := 0) (act_calls L u) fun _ _ => forging_calls L (by
      simpa using check_free L ver (m := L.onAct) (b := 0) (fun _ => rfl) (fun _ => le_rfl) fun _ => rfl) ..)
theorem framing_fits [Nonempty V] [Nonempty Y] {nv : ℕ} (ver : ∀ s π, Law.Calls all (S.Γ.verify s π) nv) {A : L.Player Y U _}
    (pl : Played Sum.isLeft onHash 1 q d h A) (u : Sends Sum.isLeft A n) : (L.asker (L.framing A)).Fits S q d (h + nv) n :=
  asker_fits L (noted_played L (fun _ => rfl) pl fun _ _ => Hop.calls_add (m := 0) (by
    simpa using check_free L ver (m := onHash) (b := 1) (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl) _) fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (noted_calls L (k := 0) (act_calls L u) fun _ _ => Hop.calls_add (n := 0) (m := 0) (by
      simpa using check_free L ver (m := L.onAct) (b := 0) (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl) _) fun _ => ⟨le_rfl, fun _ => trivial⟩)

theorem honestLifts : HonestLifts := by
  intro W K X M V Y _ _ _ _ _ _ _ S L T U o f i w r t nv q d h n hT plain C path ver
  have c₀ := @check_free _ _ _ _ _ Y _ U L _ _ _ ver
  have c₁ (g) : Law.Calls (onHash : L.Call' Y U → Bool) (checking L g) nv := by
    simpa using c₀ (m := onHash) (b := 1) (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl) g
  have c₂ (g) : Law.Calls (onBase o : L.Call' Y U → Bool) (checking L g) (r + i + nv) := by
    simpa using check_calls L (m := onBase o) (b := 1) (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl) C.root C.inst ver g
  have c₃ (g) : Law.Calls (fun c : L.Call' Y U => !c.isLeft) (checking L g) 0 := by
    simpa using c₀ (m := fun c => !c.isLeft) (b := 0) (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl) g
  have c₄ (g) : Law.Calls (L.onAct (Y := Y) (U := U)) (checking L g) 0 := by
    simpa using c₀ (m := L.onAct) (b := 0) (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl) g
  refine ⟨fun A => ⟨fun pl => ⟨asker_fits L pl, teller_tests L T hT plain pl⟩, fun u =>
    ⟨Law.calls_mono (teller_values L T (v₀ := 0) (by rintro (c | ⟨i, _ | x⟩ | c) <;> simp [Tell.oracle]) (fun _ => le_rfl) u) (by simp),
      fun pl => ⟨teller_counted L T hT plain C path pl u fun x => by split <;> simp,
        Law.calls_mono (teller_values L T (v₀ := 1) (fun _ => id) (fun _ => le_rfl) u) (by simp)⟩⟩⟩,
    fun α c claim A => forger_fits L c claim, fun A => ⟨fun pl => ?_, fun pl => ?_, fun u => ⟨?_, ?_⟩⟩,
    fun A => ⟨fun pl => ?_, fun pl => ?_, fun u => ⟨?_, ?_⟩⟩⟩
  · exact noted_played L (fun _ => rfl) pl fun _ _ => forging_calls L c₁ ..
  · exact noted_played L (fun _ => rfl) pl fun _ _ => forging_calls L c₂ ..
  · exact noted_calls L u fun _ _ => forging_calls L c₃ ..
  · exact noted_calls L (k := 0) (act_calls L u) fun _ _ => forging_calls L c₄ ..
  · exact noted_played L (fun _ => rfl) pl fun _ _ => Hop.calls_add (m := 0) (c₁ _) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact noted_played L (fun _ => rfl) pl fun _ _ => Hop.calls_add (m := 0) (c₂ _) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact noted_calls L u fun _ _ => Hop.calls_add (n := 0) (m := 1) (c₃ _) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact noted_calls L (k := 0) (act_calls L u) fun _ _ => Hop.calls_add (m := 0) (c₄ _) fun _ => ⟨le_rfl, fun _ => trivial⟩
end Vrf.Ring.QHonest
