import Vrf.Qrom.Statement.Modes
import Quantum.Proof.BaseTop
import Common.Tools.Law
import Common.Tools.Prog
/-! # The relay and the finders keep the adversary's counts -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs} {o : Q → Bool} {a c : Q' → Bool}
/-- A host whose own calls are paid from a budget `left` of its state. -/
theorem caps_budget {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {fin : α → σ → β} (left : σ → ℕ) (hp : Law.Pointwise o a 1 g)
    (hg : ∀ x s n, (o x).toNat + left s ≤ n → Law.Spends c (g x s) n fun r m => n + left r.2 ≤ m + (o x).toNat + left s)
    {t : Tree S Q R α} {q d h} (ht : t.Caps o (Law.Plain o · 1) q d h) (s : σ) :
    (t.serve g (fun a s => .ret (fin a s)) s).Caps c (Law.Plain a · 1) q d (h + left s) := by
  induction t generalizing q d h s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    refine caps_after.2 ((hg x s _ (by have := ht.1; omega)).imp fun r m hm => ?_)
    exact (ih r.1 (ht.2 _) r.2).mono (fun _ u => u) le_rfl le_rfl (by have := ht.1; omega)
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun x => plain_served hp (ht.1 x) s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem calls_le {p : Prog Q R α} {k n} (h : Law.Calls o p k) (l : k ≤ n) : Law.Calls o p n :=
  Law.calls_iff.2 (Law.spends_of_calls h l fun _ _ _ => trivial)
theorem calls_seq {p : Prog Q R α} {f : α → Prog Q R β} {k n} (h : Law.Calls o p k) (l : k ≤ n)
    (hf : ∀ y, Law.Calls o (f y) (n - k)) : Law.Calls o (p.bind f) n :=
  Law.calls_bind.2 (Law.spends_of_calls h l fun y _ hm => calls_le (hf y) hm)
theorem calls_serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, Law.Calls c (g x s) (o x).toNat)
    {p : Prog Q R α} {n} (hp : Law.Calls o p n) (s : σ) : Law.Calls c (p.serve g s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact calls_seq (hg x s) hp.1 fun y => ih _ (hp.2 _) _
end

variable {K Ky Hv Us T Z G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type} (F : Mode M Ky Hv) (Q : ℕ) (home : Us → Z)
theorem hashes_calls {n : ℕ} (x : Fin n → Z) : Law.Calls (fun _ => true) (hashes (Hv := Hv) (RG := RG) x) n := by
  have := Prog.Calls.each (o := fun _ => true) (f := fun i => call (R := Side Z Hv RG) (.inl (x i))) fun i => Prog.Calls.call_one _
  rw [mul_one] at this
  exact this.law
/-- The side calls of the relay. -/
abbrev lifted {β : Type} (p : Prog (Z ⊕ G) (Side Z Hv RG) β) :
    Prog (Keyed.Call M (Us → Ky) T (Z ⊕ G)) (Keyed.Call.Reply U (Side Z Hv RG)) β := p.via fun x => .ask (.side x) .ret
theorem lifted_calls {β : Type} (c : Keyed.Call M (Us → Ky) T (Z ⊕ G) → Bool) (hc : ∀ x, c (.side x) = false)
    (p : Prog (Z ⊕ G) (Side Z Hv RG) β) : Law.Calls c (lifted (U := U) p) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [hc], fun r => calls_le (ih r) (Nat.zero_le _)⟩
/-- The batch is refused. -/
def Refused {n : ℕ} (c : Fin n → Us × Z) (l : List (Us × Z × Hv)) : Prop :=
  Q < l.length + n ∨ ¬ (l.map (fun e => (e.1, e.2.1)) ++ List.ofFn c).Pairwise (Allowed home)
theorem front_no {n : ℕ} {c : Fin n → Us × Z} {l} (h : Refused Q home c l) :
    front (T := T) (U := U) (RG := RG) F Q home (.eval n c) l = .ret (none, l) := if_pos h
theorem front_yes {n : ℕ} {c : Fin n → Us × Z} {l} (h : ¬ Refused Q home c l) :
    front (T := T) (U := U) (RG := RG) F Q home (.eval n c) l = (lifted (hashes fun i => (c i).2) >>= fun v =>
      .ask (.keyed n fun i => F.req (c i).1 (v i)) fun y =>
      .ret (some fun i => ⟨_, y i⟩, l ++ List.ofFn fun i => ((c i).1, (c i).2, v i))) := if_neg h
theorem front_pointwise : Law.Pointwise Ask.oracle (Keyed.Call.oracle fun _ => true) 1
    (front (Us := Us) (T := T) (Z := Z) (U := U) (RG := RG) F Q home)
  | .fwd k a, _, _ => ⟨.ask (.fwd k a) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .inv k a, _, _ => ⟨.ask (.inv k a) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .test a, _, _ => ⟨.ask (.test a) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .side a, _, _ => ⟨.ask (.side a) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .eval .., _, h => nomatch h
/-- The adversary with the honest users around it, as a player of the game of keyed calls. -/
def relay (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α) :
    Attacker Unit (Keyed.Call M (Us → Ky) T (Z ⊕ G)) (Keyed.Call.Reply U (Side Z Hv RG)) α :=
  ⟨A.S, A.start, fun _ => (A.tree ()).serve (front F Q home) (fun a _ => .ret a) []⟩
variable {A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α} {q d h b : ℕ}
theorem relay_meets (hA : A.Caps Ask.oracle 1 q d h) :
    (relay F Q home A).Meets Keyed.Call.counted (Law.Plain (Keyed.Call.oracle fun _ => true) · 1) q d h := by
  refine ⟨hA.1, fun _ => caps_budget (fin := fun a _ => a) (fun _ => 0) (front_pointwise F Q home) (fun x s n hn => ?_) (hA.2 ()) []⟩
  refine Law.spends_of_calls (k := x.oracle.toNat) ?_ (by omega) fun _ _ _ => by omega
  rcases x with _ | _ | _ | ⟨n, r⟩ | _
  iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
  · by_cases e : Refused Q home r s
    · rw [front_no F Q home e]; trivial
    · rw [front_yes F Q home e]
      exact calls_seq (lifted_calls (U := U) _ (fun _ => rfl) _) le_rfl fun v => ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem relay_batches {p : Prog (Ask M Us T Z G) (Ask.Reply Hv U RG) α} (hb : Law.Calls (!·.oracle) p b) :
    Law.Calls Keyed.Call.batch (Prod.fst <$> p.serve (front F Q home) []) b := by
  refine Law.calls_map.2 (calls_serve (fun x s => ?_) hb [])
  rcases x with _ | _ | _ | ⟨n, r⟩ | _
  iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
  · by_cases e : Refused Q home r s
    · rw [front_no F Q home e]; trivial
    · rw [front_yes F Q home e]
      exact calls_seq (lifted_calls (U := U) _ (fun _ => rfl) _) (Nat.zero_le _) fun v => ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem relay_alike (hA : A.Caps Ask.oracle 1 q d h) :
    Alike (Prod.fst <$> (A.shadow ()).serve (front F Q home) []) ((relay F Q home A).shadow ()) :=
  shadow_serve (fun a _ => .ret a) (hA.2 ()) (fun _ u => stays_plain (front_pointwise F Q home) u) A.start []

variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (test : Option (Us → Ky) → (x : T) → U x)
theorem lifted_idle {β : Type} (P) (p : Prog (Z ⊕ G) (Side Z Hv RG) β) : (lifted (M := M) p).via (idle test P) = p := by
  rw [via_via]
  exact (congrArg p.via (funext fun x => bind_ret _)).trans (via_self p)
/-- The finder's host. -/
def held (x : Ask M Us T Z G) (s : (∀ k, Equiv.Perm (M k)) × List (Us × Z × Hv)) :
    Prog (Z ⊕ G) (Side Z Hv RG) (x.Reply Hv U RG × (∀ k, Equiv.Perm (M k)) × List (Us × Z × Hv)) :=
  (fun r => (r.1, s.1, r.2)) <$> (front F Q home x s.2).via (idle test s.1)
theorem held_yes {n : ℕ} {c : Fin n → Us × Z} {P l} (h : ¬ Refused Q home c l) :
    held (G := G) (RG := RG) F Q home test (.eval n c) (P, l) = (hashes fun i => (c i).2) >>= fun v =>
      .draw (unif (∀ i, M (F.key (v i)))) fun y =>
      .ret (some fun i => ⟨_, y i⟩, P, l ++ List.ofFn fun i => ((c i).1, (c i).2, v i)) := by
  rw [held, front_yes F Q home h, via_bind, lifted_idle, _root_.map_bind]; rfl
theorem held_pointwise : Law.Pointwise Ask.oracle (fun _ => true) 1 (held (Z := Z) (RG := RG) F Q home test)
  | .fwd k a, s, _ => ⟨.ret (s.1 k a), trivial, rfl⟩
  | .inv k a, s, _ => ⟨.ret ((s.1 k).symm a), trivial, rfl⟩
  | .test a, _, _ => ⟨.ret (test none a), trivial, rfl⟩
  | .side a, _, _ => ⟨.ask a .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .eval .., _, h => nomatch h
theorem counts : Counts := by
  intro K Ky Hv Us T Z G α M U RG _ _ _ _ F test Q home t ok X A q d h hA
  refine ⟨hA.1, fun _ P _ => caps_budget (g := held F Q home test) (fun s => Q - s.2.length) (held_pointwise F Q home test)
    (fun x s n hn => ?_) (hA.2 ()) (P, [])⟩
  rcases x with _ | _ | _ | ⟨m, r⟩ | _
  iterate 3 exact (by omega : n + (Q - s.2.length) ≤ n + 1 + (Q - s.2.length))
  · by_cases e : Refused Q home r s.2
    · rw [held, front_no F Q home e]; exact (by omega : n + (Q - s.2.length) ≤ n + 0 + (Q - s.2.length))
    · obtain ⟨P, l⟩ := s
      have : l.length + m ≤ Q := not_lt.1 fun u => e (.inl u)
      rw [held_yes F Q home test e]
      refine Law.spends_bind.2 (Law.spends_of_calls (hashes_calls _) (by dsimp only at hn; omega) fun v j hj y _ => ?_)
      show n + (Q - (l ++ _).length) ≤ j + 0 + (Q - l.length)
      simp only [List.length_append, List.length_ofFn]; omega
  · exact ⟨(Nat.le_add_right ..).trans hn, fun _ => by
      have : 1 + (Q - s.2.length) ≤ n := hn
      show n + (Q - s.2.length) ≤ n - 1 + 1 + (Q - s.2.length); omega⟩

end Vrf.Qrom.Modes
