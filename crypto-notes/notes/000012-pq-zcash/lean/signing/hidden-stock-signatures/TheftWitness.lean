import Theft
import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Equiv.List
/-! The hypotheses of `theft` hold together in each form and mode, and each weakened rule admits a theft. -/
namespace HiddenSigRelation.Example
/-- The hypotheses of `theft`, apart from the evidence. -/
def Setting {D X} (Y : Sys D X) (L : Log Y) (pre : Nat → In D X) (tx : Tx D X) (x : Stmt D X) (t : Target D X) : Prop :=
  NoCollision Y ∧ ¬ Forgery L ∧ Enrolled Y pre ∧ HonestEnrollment L pre x ∧ OfTx Y tx x ∧ t.Valid Y x (val Y pre 3 0)

/-! ### A ledger with an injective hash. A signature under pk is pk itself, so it is valid on every message. -/
deriving instance Countable for Eff, Tx, Stmt, In
noncomputable def H : In Nat Nat → Nat := (exists_injective_nat (In Nat Nat)).choose
noncomputable def Hmu : Nat × Msg Nat Nat → Nat := (exists_injective_nat (Nat × Msg Nat Nat)).choose
@[simp] theorem H_inj {a b} : H a = H b ↔ a = b := (exists_injective_nat (In Nat Nat)).choose_spec.eq_iff
theorem Hmu_inj {a b} : Hmu a = Hmu b → a = b := fun h => (exists_injective_nat (Nat × Msg Nat Nat)).choose_spec h

def alice : Key Nat := ⟨0, false, 1⟩
def boss : Key Nat := ⟨0, true, 2⟩
def dave : Key Nat := ⟨0, false, 3⟩
noncomputable section
/-- The handles of Alice and Dave (direct), the boss (chain) and the thief, whose key 9 is not honest. -/
def hA := H (.ak 0 false 1)
def hB := H (.ak 0 true 2)
def hD := H (.ak 0 false 3)
def hT := H (.ak 0 false 9)
/-- At e = 3 and expiry 5, the thief's own leaves have not started or have run out. -/
def pre : Nat → In Nat Nat
  | 0 => .leaf 0 0 10 hT hA
  | 1 => .leaf 0 0 10 hA hA
  | 2 => .leaf 0 0 10 hB hB
  | 3 => .leaf 0 4 10 hT hT
  | 4 => .leaf 0 0 5 hT hT
  | 5 => .leaf 0 0 10 hD hA
  | _ => .fill 0
def v : Nat → Nat → Nat
  | 0, i => H (pre i)
  | l + 1, i => H (.node l (v l (2 * i)) (v l (2 * i + 1)))
def pol := v 3 0
def lam (n : Nat) := H (.note pol n)
def eff0 : Eff Nat Nat := ⟨0, 0, pol, 0, []⟩
/-- The opening of part 1, which pins note n. -/
def eff (n : Nat) : Eff Nat Nat := ⟨1, 1, pol, 0, [lam n]⟩
def tx (n r : Nat) : Tx Nat Nat := ⟨[H (.eff eff0), H (.eff (eff n))], 5, r⟩
def sh (n r : Nat) := H (.sh (tx n r))
def msg (n r lo hi : Nat) := H (.msg (sh n r) lo hi)
/-- Part 1 of tx n 0 spends note 0 and has a dummy slot. -/
def st (n rk : Nat) : Stmt Nat Nat := ⟨1, H (.eff (eff n)), sh n 0, 5, 3, [H (.id (lam 0) 0), H (.dum 0)], rk, 0,
  Hmu (9, 0, msg n 0 1 1, some 0), Hmu (1, 0, msg n 0 1 1, some 0)⟩
/-- Dave approved part 1 of tx 0 0. Alice approved its part 0, part 1 of another transaction, and a part 1 that pins another note.
The boss certified Dave and the thief until an epoch that is past, and for another policy. If ok, Alice also approved part 1 of
tx 0 0 and the boss certified her. -/
def App (ok : Bool) (k : Key Nat) (t : Tx Nat Nat) (lo hi : Nat) (op : Nat → Eff Nat Nat) : Prop :=
  (k = alice ∧ t = tx 0 0 ∧ lo = 0 ∧ hi = 0 ∧ op = fun _ => eff0) ∨ ∃ n r, t = tx n r ∧ lo = 1 ∧ hi = 1 ∧ op = (fun _ => eff n) ∧
    ((k = alice ∧ ((n = 0 ∧ r = 1) ∨ (n = 1 ∧ r = 0) ∨ (ok = true ∧ n = 0 ∧ r = 0))) ∨ (k = dave ∧ n = 0 ∧ r = 0))
def Cert (ok : Bool) (k : Key Nat) (sub p untl : Nat) : Prop := k = boss ∧
  (((sub = hT ∨ sub = hD) ∧ p = pol ∧ untl = 5) ∨ ((sub = hT ∨ sub = hD) ∧ p = H (.fill 1) ∧ untl = 10) ∨
    (ok = true ∧ sub = hA ∧ p = pol ∧ untl = 10))
def Signed (ok : Bool) (k : Key Nat) (m : Msg Nat Nat) : Prop :=
  (∃ t lo hi op s, App ok k t lo hi op ∧ m = (0, H (.msg (H (.sh t)) lo hi), s)) ∨
  ∃ sub p untl, Cert ok k sub p untl ∧ m = (1, H (.cert sub p untl), none)
/-- T holds every pair that is not a forgery. -/
def sys (ok : Bool) : Sys Nat Nat where
  H := H
  S _ := True
  Ver _ pk _ s := s = pk
  exp _ pk := pk
  R _ xk _ w := w = xk
  dec _ _ _ w := w
  T m s := ∀ k, k = alice ∨ k = boss ∨ k = dave → s = k.pk → Signed ok k m
  digestForm _ := True
  Hmu := Hmu
  Smu _ := True
  Str _ := True
  R0 _ pk _ w := w = pk
  dec0 _ _ _ w := w
theorem op {ok a} : Op (sys ok) a (H a) := ⟨trivial, rfl⟩
def log (ok : Bool) : Log (sys ok) where
  honest k := k = alice ∨ k = boss ∨ k = dave
  Signed := Signed ok
  App := App ok
  Cert := Cert ok
  held _ _ := ⟨trivial, trivial⟩
  kf _ _ _ _ r := r
  kf0 _ _ _ _ _ r := r
  approve k d salt _ s := by
    rcases s with ⟨t, lo, hi, o, s, a, e⟩ | ⟨_, _, _, _, e⟩ <;> cases e
    refine ⟨t, lo, hi, o, _, a, op, op, fun j h1 h2 => ?_⟩
    rcases a with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨n, r, rfl, rfl, rfl, rfl, _⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨_, rfl, op⟩
    · obtain rfl : j = 1 := by omega
      exact ⟨_, rfl, op⟩
  certify k d salt _ s := by
    rcases s with ⟨_, _, _, _, _, _, e⟩ | ⟨sub, p, u, c, e⟩ <;> cases e
    exact ⟨sub, p, u, c, op⟩
end
theorem val_eq (ok) : ∀ l i, val (sys ok) pre l i = v l i
  | 0, _ => rfl
  | l + 1, i => by rw [val, v, val_eq, val_eq]; rfl
theorem live {n rk a b} (h : Live pre (st n rk) a b) : b = hA ∨ b = hB := by
  obtain ⟨j, _, _, _, _, e, h1, h2⟩ := h
  unfold pre at e
  split at e <;> cases e <;> simp_all [st]
theorem setting (ok n rk) : Setting (sys ok) (log ok) pre (tx n 0) (st n rk) (.note 0 0 0) ∧
    Setting (sys ok) (log ok) pre (tx n 0) (st n rk) (.eff (eff n)) := by
  have a : NoCollision (sys ok) := ⟨fun _ _ _ _ => H_inj.1, fun _ _ _ _ => Hmu_inj, fun _ _ _ _ _ _ => id⟩
  have b : ¬ Forgery (log ok) := fun ⟨k, _, _, hk, t, e, n⟩ => n (t k hk e)
  have c : Enrolled (sys ok) pre := ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  have d : HonestEnrollment (log ok) pre (st n rk) := by
    refine ⟨fun _ _ h => ?_, fun k sub u _ ce lt => ?_⟩
    · rcases live h with rfl | rfl
      exacts [⟨alice, .inl rfl, .inr rfl⟩, ⟨boss, .inr (.inl rfl), .inr rfl⟩]
    · rcases ce.2 with ⟨_, _, rfl⟩ | ⟨_, e, _⟩ | ⟨_, rfl, _⟩
      · cases Nat.lt_irrefl _ lt
      · cases H_inj.1 e
      · exact ⟨alice, .inl rfl, rfl⟩
  exact ⟨⟨a, b, c, d, ⟨rfl, op, rfl⟩, _, _, val_eq ok 3 0 ▸ op, op, rfl⟩, a, b, c, d, ⟨rfl, op, rfl⟩, op, (val_eq ok 3 0).symm⟩
theorem not_approved {n rk} (h : n = 0 ∨ n = 1) : ¬ Approved (log false) pre (tx n 0) (st n rk) (.note 0 0 0) := by
  rintro ⟨a, b, lv, _, all⟩
  rcases live lv with rfl | rfl
  · rcases all alice ⟨.inl rfl, .inr rfl⟩ with
      ⟨_, lo, hi, o, ⟨_, _, rfl, rfl, _⟩ | ⟨n', r, e, rfl, rfl, rfl, ⟨_, c⟩ | ⟨c, _⟩⟩, h1, h2, _, ag⟩ | ⟨e, _⟩
    · cases h2
    · have ag : [lam n'][0]? = some (H (.note (val (sys false) pre 3 0) 0)) := ag
      rw [val_eq] at ag
      have e : n = n' ∧ 0 = r := by simpa [tx, eff, lam] using e
      have : n' = 0 := by simpa [lam, pol] using ag
      simp at c; omega
    · cases c
    · cases e
  · rcases all boss ⟨.inr (.inl rfl), .inr rfl⟩ with ⟨e, _⟩ | ⟨_, sub, u, k', ⟨_, ⟨_, _, rfl⟩ | ⟨_, e, _⟩ | ⟨e, _⟩⟩, lt, _⟩
    · cases e
    · cases Nat.lt_irrefl _ lt
    · cases H_inj.1 e
    · cases e

theorem c12 (ok rk) : C12 (sys ok) (st 0 rk) 1 1 pol := by
  refine ⟨eff 0, op, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun l idl g => ?_⟩
  match l, g with
  | 0, g => cases g; exact .inl ⟨0, 0, _, op, rfl, op⟩
  | 1, g => cases g; exact .inr ⟨0, op⟩
theorem path (ok) : ∀ j, j < 5 → Path (sys ok) (H (pre j)) 3 pol
  | 0, _ => .left (.left (.left .here op) op) op
  | 1, _ => .left (.left (.right .here op) op) op
  | 2, _ => .left (.right (.left .here op) op) op
  | 3, _ => .left (.right (.right .here op) op) op
  | 4, _ => .right (.left (.left .here op) op) op
theorem c3 (ok) : C3 (sys ok) 0 hT hA pol 5 3 ∧ C3 (sys ok) 0 hA hA pol 5 3 ∧ C3 (sys ok) 0 hB hB pol 5 3 :=
  ⟨⟨0, 10, _, op, path ok 0 (by decide), by decide, by decide⟩, ⟨0, 10, _, op, path ok 1 (by decide), by decide, by decide⟩,
    0, 10, _, op, path ok 2 (by decide), by decide, by decide⟩
theorem tT (ok m) : (sys ok).T m 9 := by rintro k (rfl | rfl | rfl) e <;> cases e
theorem tA {ok m} (h : Signed ok alice m) : (sys ok).T m 1 := by
  rintro k (rfl | rfl | rfl) e
  · exact h
  all_goals cases e
theorem rowT (ok m) : Row (sys ok) 0 hT false m := ⟨9, 9, op, rfl, tT ok m⟩
theorem rowA {ok m} (h : Signed ok alice m) : Row (sys ok) 0 hA false m := ⟨1, 1, op, rfl, tA h⟩
theorem rowB {ok sub p u} (h : Cert ok boss sub p u) : Row (sys ok) 0 hB true (1, H (.cert sub p u), none) := by
  refine ⟨2, 2, op, rfl, ?_⟩
  rintro k (rfl | rfl | rfl) e
  · cases e
  · exact .inr ⟨_, _, _, h, rfl⟩
  · cases e
theorem signed {ok n r s} (h : (n = 0 ∧ r = 1) ∨ (n = 1 ∧ r = 0) ∨ (ok = true ∧ n = 0 ∧ r = 0)) :
    Signed ok alice (0, msg n r 1 1, s) := .inl ⟨tx n r, 1, 1, _, s, .inr ⟨n, r, rfl, rfl, rfl, rfl, .inl ⟨rfl, h⟩⟩, rfl⟩

/-- P holds of a statement in a ledger that meets the hypotheses, for a target of either kind. -/
def Occurs (P : Sys Nat Nat → Stmt Nat Nat → Prop) : Prop :=
  ∃ Y L pre tx x nu phi l o, Setting Y L pre tx x (.note nu phi l) ∧ Setting Y L pre tx x (.eff o) ∧ P Y x
/-- The inline relation in the mode M. -/
def InlineIn (M : Sys Nat Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop) (Y : Sys Nat Nat) (x : Stmt Nat Nat) : Prop := Inline Y x ∧
  ∃ alg lo hi p a1 a2 m, C12 Y x lo hi p ∧ C3 Y alg a1 a2 p x.eexp x.e ∧ Op Y (.msg x.sh lo hi) m ∧ M Y alg a1 a2 p m x.eexp
/-- Every mode and every form has valid witnesses. -/
theorem forms_occur : Occurs (InlineIn Pair) ∧ Occurs (InlineIn Single) ∧ Occurs (InlineIn Chain) ∧
    Occurs Digest ∧ Occurs Detached ∧ Occurs Wrapped ∧ Occurs Early ∧ Occurs WrappedEarly := by
  have o : ∀ {P} rk, P (sys true) (st 0 rk) → Occurs P := fun rk h =>
    ⟨_, _, _, _, _, _, _, _, _, (setting true 0 rk).1, (setting true 0 rk).2, h⟩
  have s : ∀ s, Signed true alice (0, msg 0 0 1 1, s) := fun _ => signed (.inr (.inr ⟨rfl, rfl, rfl⟩))
  have pair : Auth (sys true) 0 1 1 hT hA pol (sh 0 0) 5 := ⟨_, op, .inl ⟨rowT _ _, rowA (s _)⟩⟩
  have c := (c3 true).1
  have rk : RK (sys true) 0 1 1 pol _ := ⟨0, _, op, op⟩
  have inl : Inline (sys true) (st 0 0) := ⟨0, 1, 1, pol, c12 _ _, _, _, c, pair⟩
  refine ⟨o 0 ⟨inl, 0, 1, 1, pol, hT, hA, _, c12 _ _, c, op, rowT _ _, rowA (s _)⟩,
    o 0 ⟨inl, 0, 1, 1, pol, hA, hA, _, c12 _ _, (c3 _).2.1, op, rfl, rowA (s _)⟩,
    o 0 ⟨inl, 0, 1, 1, pol, hB, hB, _, c12 _ _, (c3 _).2.2, op, rfl, hA, 10, _, op, by decide,
      rowB ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩, rowA (s _)⟩,
    o 0 ⟨trivial, ⟨1, 1, hT, hA, pol, _, c12 _ _, c, op, ⟨9, _, op, trivial, rfl⟩, 1, _, op, trivial, rfl⟩,
      ⟨9, _, 9, trivial, trivial, rfl, rfl, tT _ _⟩, 1, _, 1, trivial, trivial, rfl, rfl, tA (s _)⟩,
    o _ ⟨⟨0, 1, 1, pol, c12 _ _, rk⟩, 0, 1, 1, pol, rk, _, _, c, pair⟩,
    o 0 ⟨_, _, op, ⟨_, 0, 1, 1, pol, _, _, c12 _ _, op, rk, op⟩, 0, 1, 1, pol, _, _, _, _, rk, op, _, _, c, pair⟩,
    o _ ⟨⟨0, 1, 1, hT, hA, pol, 0, _, c12 _ _, c, op, op⟩, 0, 1, 1, hT, hA, pol, 0, _, op, op, pair⟩,
    o 0 ⟨_, _, op, ⟨_, 0, 1, 1, hT, hA, pol, 0, _, _, _, c12 _ _, c, op, op, op, op⟩,
      0, 1, 1, hT, hA, pol, 0, _, _, _, _, op, op, op, pair⟩⟩

/-- P holds of a part that is not approved, in a ledger that meets the hypotheses. -/
def Steals (P : Sys Nat Nat → Stmt Nat Nat → Prop) : Prop :=
  ∃ Y L pre tx x t, Setting Y L pre tx x t ∧ ¬ Approved L pre tx x t ∧ P Y x
theorem steals {P : Sys Nat Nat → Stmt Nat Nat → Prop} (rk) (h : P (sys false) (st 0 rk)) : Steals P :=
  ⟨_, _, _, _, _, _, (setting false 0 rk).1, not_approved (.inl rfl), h⟩
/-- Single mode without ak1 = ak2, or pair mode with one check. -/
theorem one_signature : Steals fun Y x => ∃ alg lo hi p a1 a2 m, C12 Y x lo hi p ∧ C3 Y alg a1 a2 p x.eexp x.e ∧
    Op Y (.msg x.sh lo hi) m ∧ Row Y alg a1 false (0, m, none) :=
  steals 0 ⟨0, 1, 1, pol, hT, hA, _, c12 _ _, (c3 _).1, op, rowT _ _⟩
/-- (C3) stays in the first proof while rk omits the handles. -/
theorem leaf_in_first_proof : Steals fun Y x =>
    (∃ alg lo hi p a1 a2, C12 Y x lo hi p ∧ C3 Y alg a1 a2 p x.eexp x.e ∧ RK Y alg lo hi p x.rk) ∧
    ∃ alg lo hi p a1 a2, RK Y alg lo hi p x.rk ∧ Auth Y alg lo hi a1 a2 p x.sh x.eexp :=
  steals _ ⟨⟨0, 1, 1, pol, _, _, c12 _ _, (c3 _).1, 0, _, op, op⟩, 0, 1, 1, pol, hT, hT, ⟨0, _, op, op⟩, _, op, .inr (.inl ⟨rfl, rowT _ _⟩)⟩
/-- The epoch e is free. -/
theorem free_epoch : Steals fun Y x => ∃ alg lo hi p e, C12 Y x lo hi p ∧ AuthPlus Y alg lo hi p x.sh x.eexp e :=
  steals 0 ⟨0, 1, 1, pol, 4, c12 _ _, hT, hT, ⟨4, 10, _, op, path _ 3 (by decide), by decide, by decide⟩,
    _, op, .inr (.inl ⟨rfl, rowT _ _⟩)⟩
/-- The expiry is free in (C3). -/
theorem free_expiry : Steals fun Y x => ∃ alg lo hi p a1 a2 ee, C12 Y x lo hi p ∧ C3 Y alg a1 a2 p ee x.e ∧
    Auth Y alg lo hi a1 a2 p x.sh x.eexp :=
  steals 0 ⟨0, 1, 1, pol, hT, hT, 4, c12 _ _, ⟨0, 5, _, op, path _ 4 (by decide), by decide, by decide⟩,
    _, op, .inr (.inl ⟨rfl, rowT _ _⟩)⟩
/-- The expiry is free in the test of a certificate. -/
theorem expired_certificate : Steals fun Y x => ∃ alg lo hi p a1 a2 ee, C12 Y x lo hi p ∧ C3 Y alg a1 a2 p x.eexp x.e ∧
    Auth Y alg lo hi a1 a2 p x.sh ee :=
  steals 0 ⟨0, 1, 1, pol, hB, hB, 4, c12 _ _, (c3 _).2.2, _, op,
    .inr (.inr ⟨rfl, hT, 5, _, op, by decide, rowB ⟨rfl, .inl ⟨.inl rfl, rfl, rfl⟩⟩, rowT _ _⟩)⟩
/-- A certificate may name another policy. -/
theorem other_policy : Steals fun Y x => ∃ alg lo hi p a1 a2 p', C12 Y x lo hi p ∧ C3 Y alg a1 a2 p x.eexp x.e ∧
    Auth Y alg lo hi a1 a2 p' x.sh x.eexp :=
  steals 0 ⟨0, 1, 1, pol, hB, hB, _, c12 _ _, (c3 _).2.2, _, op,
    .inr (.inr ⟨rfl, hT, 10, _, op, by decide, rowB ⟨rfl, .inr (.inl ⟨.inl rfl, rfl, rfl⟩)⟩, rowT _ _⟩)⟩
/-- The signed range is not the range of (C1). -/
theorem other_range : Steals fun Y x => ∃ alg lo hi p lo' hi', C12 Y x lo hi p ∧ AuthPlus Y alg lo' hi' p x.sh x.eexp x.e :=
  steals 0 ⟨0, 1, 1, pol, 0, 0, c12 _ _, hA, hA, (c3 _).2.1, _, op,
    .inr (.inl ⟨rfl, rowA (.inl ⟨tx 0 0, 0, 0, _, _, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)⟩)⟩
/-- The signed sh is not the statement's. -/
theorem other_transaction : Steals fun Y x => ∃ alg lo hi p s, C12 Y x lo hi p ∧ AuthPlus Y alg lo hi p s x.eexp x.e :=
  steals 0 ⟨0, 1, 1, pol, sh 0 1, c12 _ _, hA, hA, (c3 _).2.1, _, op, .inr (.inl ⟨rfl, rowA (signed (.inl ⟨rfl, rfl⟩))⟩)⟩
/-- (C2) without the test of the pin. -/
theorem no_pin : Steals fun Y x => ∃ alg p, ∃ o : Eff Nat Nat, Op Y (.eff o) x.u ∧ o.pol = p ∧ o.lo ≤ x.i ∧ x.i ≤ o.hi ∧
    (∀ idl ∈ x.ids, (∃ nu phi lam, Op Y (.note p nu) lam ∧ Op Y (.id lam phi) idl) ∨ ∃ z, Op Y (.dum z) idl) ∧
    AuthPlus Y alg o.lo o.hi p x.sh x.eexp x.e := by
  refine ⟨_, _, _, _, _, _, (setting false 1 0).1, not_approved (.inr rfl), 0, pol, eff 1, op, rfl, Nat.le_refl _, Nat.le_refl _,
    fun _ h => ?_, hA, hA, (c3 _).2.1, _, op, .inr (.inl ⟨rfl, rowA (signed (.inr (.inl ⟨rfl, rfl⟩)))⟩)⟩
  rcases List.mem_pair.1 h with rfl | rfl
  exacts [.inl ⟨0, 0, _, op, op⟩, .inr ⟨0, op⟩]
/-- The two proofs of a split form do not share the policy. -/
theorem unlinked_policy : Steals fun Y x => ∃ alg lo hi p p', C12 Y x lo hi p ∧ AuthPlus Y alg lo hi p' x.sh x.eexp x.e :=
  steals 0 ⟨0, 1, 1, pol, _, c12 _ _, hT, hT,
    ⟨0, 10, _, op, .left (s := 0) (.left (s := 0) (.left (s := 0) .here op) op) op, by decide, by decide⟩,
    _, op, .inr (.inl ⟨rfl, rowT _ _⟩)⟩
/-- The wrapped form with d left out of X: the inner proof is for the thief's own part. -/
theorem inner_statement_free : Steals fun Y x => ∃ x' alg lo hi p, x'.sh = x.sh ∧ x'.eexp = x.eexp ∧ x'.e = x.e ∧
    C12 Y x' lo hi p ∧ AuthPlus Y alg lo hi p x.sh x.eexp x.e :=
  steals 0 ⟨⟨1, H (.eff ⟨1, 1, _, 0, []⟩), sh 0 0, 5, 3, [], 0, 0, 0, 0⟩, 0, 1, 1, _, rfl, rfl, rfl,
    ⟨_, op, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ g => by cases g⟩, hT, hT,
    ⟨0, 10, _, op, .left (s := 0) (.left (s := 0) (.left (s := 0) .here op) op) op, by decide, by decide⟩,
    _, op, .inr (.inl ⟨rfl, rowT _ _⟩)⟩
/-- The digest form, where the statement for mu2 does not recompute mu2 from the key that signs. -/
theorem digest_key_free : Steals fun Y x =>
    (∃ lo hi a1 a2 p m, C12 Y x lo hi p ∧ C3 Y x.alg a1 a2 p x.eexp x.e ∧ Op Y (.msg x.sh lo hi) m ∧
      Opens Y x.alg a1 m x.mu1 ∧ Opens Y x.alg a2 m x.mu2) ∧ SignedDigest Y x.alg x.mu1 ∧
    ∃ pk pk' M w, Y.Hmu (Y.exp x.alg pk', M) = x.mu2 ∧ Y.R0 x.alg pk x.mu2 w ∧ Y.T M (Y.dec0 x.alg pk x.mu2 w) :=
  steals 0 ⟨⟨1, 1, hT, hA, pol, _, c12 _ _, (c3 _).1, op, ⟨9, _, op, trivial, rfl⟩, 1, _, op, trivial, rfl⟩,
    ⟨9, _, 9, trivial, trivial, rfl, rfl, tT _ _⟩, 9, 1, _, 9, rfl, rfl, tT _ _⟩

/-! ### A ledger whose hash has 14 values: the digest of an input is its position in the list of inputs held. -/
namespace Short
def tx : Tx Nat Nat := ⟨[10], 5, 0⟩
def o : Eff Nat Nat := ⟨0, 0, 7, 0, [8]⟩
def x : Stmt Nat Nat := ⟨0, 10, 11, 5, 3, [9], 0, 0, 0, 0⟩
def held : List (In Nat Nat) :=
  [.ak 0 false 1, .leaf 0 0 10 0 0, .fill 0, .node 0 1 2, .node 0 2 2, .node 1 3 4, .node 1 4 4, .node 2 5 6,
   .note 7 0, .id 8 0, .eff o, .sh tx, .msg 11 0 0]
def sys : Sys Nat Nat where
  H a := held.idxOf a
  S a := a ∈ held
  Ver _ pk _ s := s = pk
  exp _ pk := pk
  R _ xk _ w := w = xk
  dec _ _ _ w := w
  T m s := m = (0, 12, none) ∧ s = 1
  digestForm _ := False
  Hmu _ := 0
  Smu _ := False
  Str _ := True
  R0 _ _ _ _ := False
  dec0 _ _ _ _ := 0
instance {a d} : Decidable (Op sys a d) := inferInstanceAs (Decidable (a ∈ held ∧ held.idxOf a = d))
def pre (j : Nat) : In Nat Nat := if j = 0 then .leaf 0 0 10 0 0 else .fill 0
def log : Log sys where
  honest k := k = alice
  Signed _ m := m = (0, 12, none)
  App _ t lo hi op := t = tx ∧ lo = 0 ∧ hi = 0 ∧ op = fun _ => o
  Cert _ _ _ _ := False
  held k e := by subst e; exact ⟨List.mem_cons_self, trivial⟩
  kf _ _ _ _ r := r
  kf0 _ _ _ _ f := f.elim
  approve k d salt _ s := by
    cases s
    refine ⟨tx, 0, 0, fun _ => o, 11, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, fun j _ hj => ⟨10, ?_, (by decide : Op sys (.eff o) 10)⟩⟩
    obtain rfl : j = 0 := by omega
    rfl
  certify _ _ _ _ s := by cases s
end Short
open Short in
/-- The hypotheses do not ask for an injective hash, nor that a signature be valid on one message only. -/
theorem short_hash : ∃ (Y : Sys Nat Nat) (L : Log Y) (pre : _) (tx : _) (x : _) (t : Target Nat Nat),
    Setting Y L pre tx x t ∧ Evidence Y x ∧ (∀ a, Y.H a < 14) ∧
    ∃ k m' s, L.honest k ∧ L.Signed k m' ∧ Y.T m' s ∧ ∀ m, Y.Ver k.alg k.pk m s := by
  have inj : ∀ p ∈ held, ∀ q ∈ held, held.idxOf p = held.idxOf q → p = q := by decide
  have nodes : ∀ l, l < 3 → ∀ i, i < 4 → (i + 1) * 2 ^ (l + 1) ≤ 8 →
      In.node l (val Short.sys Short.pre l (2 * i)) (val Short.sys Short.pre l (2 * i + 1)) ∈ held := by decide
  refine ⟨Short.sys, Short.log, Short.pre, Short.tx, x, .note 0 0 0,
    ⟨⟨fun p q hp hq => inj p hp q hq, fun _ _ f => f.elim, fun _ _ _ f => f.elim⟩, fun ⟨_, _, _, _, t, _, n⟩ => n t.1, ⟨?_, ?_⟩,
      ⟨?_, fun _ _ _ _ f => f.elim⟩, ⟨rfl, by decide, rfl⟩, 8, 9, by decide, by decide, rfl⟩,
    .inl ⟨0, 0, 0, 7, ⟨o, by decide, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩, 0, 0,
      ⟨0, 10, 1, by decide, .left (y := 5) (s := 6) (.left (y := 3) (s := 4) (.left (y := 1) (s := 2) .here (by decide)) (by decide)) (by decide),
        by decide, by decide⟩, 12, by decide, .inr (.inl ⟨rfl, 1, 1, by decide, rfl, rfl, rfl⟩)⟩,
    fun a => Nat.lt_succ_of_le List.idxOf_le_length, alice, _, 1, rfl, rfl, ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro j _
    show Short.pre j ∈ held
    unfold Short.pre held
    split <;> simp
  · intro l i hl
    have h2 : 2 ^ (l + 1) ≤ 8 := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)) hl
    have h3 : l < 3 := by
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (show 2 ^ (l + 1) ≤ 2 ^ 3 from h2); omega
    have h4 : (i + 1) * 2 ≤ 8 :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by rw [Nat.pow_succ]; have := Nat.two_pow_pos l; omega)) hl
    exact nodes l h3 i (by omega) hl
  · rintro a1 a2 ⟨j, _, _, _, _, e, _⟩
    refine ⟨alice, rfl, .inr ?_⟩
    unfold Short.pre at e
    split at e <;> cases e
    rfl
  · intro l idl g
    match l, g with
    | 0, g => cases g; exact .inl ⟨0, 0, 8, by decide, rfl, by decide⟩
end HiddenSigRelation.Example
#print axioms HiddenSigRelation.Example.forms_occur
#print axioms HiddenSigRelation.Example.short_hash
