import LedgerRules.SafeBase
/-! The tagged hash over a compression C on field words and a hash Gb on encoded inputs (both parameters). No collision and no preimage of z among the primitive calls gives the same for H. -/
namespace LedgerRules.TenWordLedger
open LedgerRules.Safe
abbrev p : Nat := 2130706433
abbrev F := Fin p
abbrev T4 := F × F × F × F
def fp (n : Nat) : F := ⟨n % p, Nat.mod_lt _ (by decide)⟩
/-- a primitive call: C on (a, b, tag), or Gb on an encoded input -/
inductive PC (W β : Type) | c (a b : W) (t : T4) | b (x : β)
structure Mode (W β : Type) where
  z : W
  C : W → W → T4 → W
  Gb : β → W
  chid : F × F × F
  pub : Nat → Bool                 -- tags on C
  enc : Call W → Option β          -- where Gb reads a call
  wid : W → Option (F × F × F)     -- (f, lo, fmt) of a record's number word
structure Mode.Ok (M : Mode W β) : Prop where
  enc : ∀ a b x, a.1 < 2047 → b.1 < 2047 → M.enc a = some x → M.enc b = some x → a = b
  wid : ∀ a b x, M.wid a = some x → M.wid b = some x → a = b
namespace Mode
variable {W β : Type} (M : Mode W β)
def G : PC W β → W | .c a b t => M.C a b t | .b x => M.Gb x
def tg (t j : Nat) : F := fp (t + 1 + 2048 * j)
def τ (t j : Nat) : T4 := (tg t j, M.chid)
/-- chain on k words, list reversed: call i has tag 32 k + i -/
def ch (t k : Nat) : List W → W × List (PC W β)
  | [] => (M.z, []) | [x] => (x, [])
  | x :: y :: r => let u := ch t k (y :: r); let c := PC.c u.1 x (M.τ t (32 * k + (r.length + 1))); (M.G c, c :: u.2)
/-- total extension to inputs that no node, device or circuit evaluates (tag parts 0 and 1, otherwise unused) -/
def totChain (t : Nat) : List W → W × List (PC W β)
  | [] => (M.z, []) | x :: r => let u := totChain t r; let c := PC.c u.1 x (M.τ t 0); (M.G c, c :: u.2)
def total (t : Nat) (xs : List W) : PC W β × List (PC W β) := (.c (M.totChain t xs).1 M.z (M.τ t 1), (M.totChain t xs).2)
/-- last call, earlier calls -/
def plan (t : Nat) (xs : List W) : PC W β × List (PC W β) :=
  if M.pub t = false then match M.enc (t, xs) with | some x => (.b x, []) | none => M.total t xs
  else if t = 64 then match xs with
    | [a, b, c, d] => (.c (M.C a b (M.τ t 129)) (M.C c d (M.τ t 129)) (M.τ t 130), [.c a b (M.τ t 129), .c c d (M.τ t 129)]) | _ => M.total t xs
  else if t = 71 then match xs with
    | [c, n, y] => (match M.wid n with | some w => (.c c y (tg t 65, w), []) | none => M.total t xs) | _ => M.total t xs
  else match xs.reverse with
    | [] => M.total t xs
    | [x] => (.c x M.z (M.τ t 33), [])
    | x :: y :: r => if r.length + 2 < 32 then let k := r.length + 2; (.c (M.ch t k (y :: r)).1 x (M.τ t (32 * k + (r.length + 1))), (M.ch t k (y :: r)).2) else M.total t xs
def H0 (t : Nat) (xs : List W) : W := M.G (M.plan t xs).1
def cs (a : Call W) : List (PC W β) := (M.plan a.1 a.2).1 :: (M.plan a.1 a.2).2
/-- no collision (within C, within Gb, or across) and no preimage of z among primitive calls -/
structure Clean (E : List (PC W β)) : Prop where
  inj : ∀ a ∈ E, ∀ b ∈ E, M.G a = M.G b → a = b
  nz : ∀ a ∈ E, M.G a ≠ M.z
inductive Plan : Nat → List W → PC W β × List (PC W β) → Prop
  | b {t xs x} : M.enc (t, xs) = some x → Plan t xs (.b x, [])
  | total {t xs} : Plan t xs (.c (M.totChain t xs).1 M.z (tg t 1, M.chid), (M.totChain t xs).2)
  | leaf {a b c d} : Plan 64 [a, b, c, d] (.c (M.C a b (M.τ 64 129)) (M.C c d (M.τ 64 129)) (tg 64 130, M.chid), [.c a b (M.τ 64 129), .c c d (M.τ 64 129)])
  | link {c n y w} : M.wid n = some w → Plan 71 [c, n, y] (.c c y (tg 71 65, w), [])
  | one {t x} : Plan t [x] (.c x M.z (tg t 33, M.chid), [])
  | many {t xs x y r} : t ≠ 71 → xs.reverse = x :: y :: r → r.length + 2 < 32 →
      Plan t xs (.c (M.ch t (r.length + 2) (y :: r)).1 x (tg t (32 * (r.length + 2) + (r.length + 1)), M.chid), (M.ch t (r.length + 2) (y :: r)).2)
theorem plan_is (t xs) : M.Plan t xs (M.plan t xs) := by
  unfold plan
  split; · split; exact .b ‹_›; exact .total
  split; · subst t; split; exact .leaf; exact .total
  split; · subst t; split; · split; exact .link ‹_›; exact .total
           exact .total
  split; exact .total
  · next e => cases List.reverse_eq_iff.1 e; exact .one
  · split; exact .many ‹_› ‹_› ‹_›; exact .total
theorem tg_inj {t j t' j'} (a : t < 2047) (b : t' < 2047) (c : j < 1024) (d : j' < 1024) (e : tg t j = tg t' j') : t = t' ∧ j = j' := by
  simp only [tg, fp, p, Fin.mk.injEq] at e; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
variable {M} {E : List (PC W β)} (h : M.Clean E)
include h
theorem ch_inj {t k} : ∀ {l m : List W}, l.length = m.length → (M.ch t k l).2 ⊆ E → (M.ch t k m).2 ⊆ E → (M.ch t k l).1 = (M.ch t k m).1 → l = m
  | [], [], _, _, _, _ => rfl
  | [_], [_], _, _, _, e => by cases e; rfl
  | _ :: _ :: _, _ :: _ :: _, n, a, b, e => by
    have := h.inj _ (a (.head _)) _ (b (.head _)) e
    injection this with u v _
    rw [v, ch_inj (Nat.succ.inj n) (fun _ q => a (.tail _ q)) (fun _ q => b (.tail _ q)) u]
theorem totChain_inj {t} : ∀ {l m : List W}, (M.totChain t l).2 ⊆ E → (M.totChain t m).2 ⊆ E → (M.totChain t l).1 = (M.totChain t m).1 → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, b, e => (h.nz _ (b (.head _)) e.symm).elim
  | _ :: _, [], a, _, e => (h.nz _ (a (.head _)) e).elim
  | _ :: _, _ :: _, a, b, e => by
    have := h.inj _ (a (.head _)) _ (b (.head _)) e
    injection this with u v _
    rw [v, totChain_inj (fun _ q => a (.tail _ q)) (fun _ q => b (.tail _ q)) u]
theorem Plan.inj (ok : M.Ok) {t xs u t' ys v} (a : M.Plan t xs u) (b : M.Plan t' ys v) (l : t < 2047) (l' : t' < 2047) (su : u.2 ⊆ E) (sv : v.2 ⊆ E) (e : u.1 = v.1) :
    (t, xs) = (t', ys) := by
  rcases a with a | _ | _ | a | _ | @⟨_, _, _, _, r, a0, a, a1⟩ <;> rcases b with b | _ | _ | b | _ | @⟨_, _, _, _, r', b0, b, b1⟩
  · exact ok.enc _ _ _ l l' a (PC.b.inj e ▸ b)
  all_goals first | have e' := PC.c.inj e | cases e
  all_goals obtain ⟨e1, e2, e3⟩ := e'; obtain ⟨e3, e4⟩ := Prod.mk.inj e3; obtain ⟨q1, q2⟩ := tg_inj l l' (by omega) (by omega) e3
  any_goals omega
  · subst q1; rw [totChain_inj h su sv e1]
  · have x := h.inj _ (su (.head _)) _ (sv (.head _)) e1
    have y := h.inj _ (su (.tail _ (.head _))) _ (sv (.tail _ (.head _))) e2
    injection x with x1 x2; injection y with y1 y2; rw [x1, x2, y1, y2]
  · rw [e1, e2, ok.wid _ _ _ a (e4 ▸ b)]
  · rw [q1, e1]
  · subst q1; have n : r.length = r'.length := by omega
    rw [n] at e1 su
    rw [← List.reverse_reverse xs, ← List.reverse_reverse ys, a, b, e2, ch_inj h (by simp [n]) su sv e1]
omit h
theorem red (ok : M.Ok) {D : List (Call W)} (tg : ∀ a ∈ D, a.1 < 2047) (h : M.Clean (D.flatMap M.cs)) : NC M.H0 M.z D :=
  have s : ∀ a ∈ D, M.cs a ⊆ D.flatMap M.cs := fun a m _ q => List.mem_flatMap.2 ⟨a, m, q⟩
  ⟨fun a m b n e => Plan.inj h ok (M.plan_is ..) (M.plan_is ..) (tg a m) (tg b n) (fun _ q => s a m (.tail _ q)) (fun _ q => s b n (.tail _ q))
    (h.inj _ (s a m (.head _)) _ (s b n (.head _)) e), fun a m => h.nz _ (s a m (.head _))⟩
end Mode
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.Mode.red
