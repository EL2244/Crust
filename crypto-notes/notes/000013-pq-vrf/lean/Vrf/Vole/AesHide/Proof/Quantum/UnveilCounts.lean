import Vrf.Vole.AesHide.Statement.Unveil
import Vrf.Vole.AesHide.Proof.Tests
import Vrf.Qrom.Counted
import Quantum.Puncture.Main
import Quantum.Proof.UnrollLift
/-! # The counts of the finders -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Function Quantum Quantum.Puncture Quantum.Textbook Qrom
variable {P : Params} {G α β : Type} {RG : G → Type} {S : Regs}

section Budgets
variable {Q : Type} {R : Q → Type} {a o : Q → Bool} {j : ℕ}
theorem budget_mono {t : Tree S Q R α} {q d h q' d' h'} (u : Budget a o j t q d h) (hq : q ≤ q') (hd : d ≤ d') (hh : h ≤ h') :
    Budget a o j t q' d' h' := by
  induction t generalizing q d h q' d' h' with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) hq hd hh
  | ask x k ih => exact ⟨u.1.trans hh, fun r => ih r (u.2 r) hq hd (by omega)⟩
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i) hq hd hh⟩
  | layer l f k ih =>
    exact u.imp (fun u => ⟨u.1, ih u.2 hq hd hh⟩) fun u => ⟨u.1, u.2.1.trans hq, u.2.2.1.trans hd, ih u.2.2.2 (by omega) (by omega) hh⟩
theorem budget_after {p : Prog Q R β} {k : β → Tree S Q R α} {m q d h} (hp : Law.Calls o p m) (hk : ∀ b, Budget a o j (k b) q d h) :
    Budget a o j (after p k) q d (m + h) := by
  induction p generalizing m with
  | ret b => exact budget_mono (hk b) le_rfl le_rfl (by omega)
  | draw ω f ih => exact fun b hb => ih b (hp b hb)
  | ask x f ih => exact ⟨hp.1.trans (by omega), fun r => budget_mono (ih r (hp.2 r)) le_rfl le_rfl (by have := hp.1; omega)⟩
/-- A layer whose routines make c calls, with c = 0 or 1. -/
theorem budget_layer {l} {f : S.X → Prog Q R S.V} {k : Tree S Q R α} {c q d h} (hc : c ≤ 1) (hf : ∀ x, Reads a o (f x) c)
    (hk : Budget a o 1 k q d h) : Budget a o 1 (.layer l f k) (c * l.card + q) (c + d) h := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
  · exact .inl ⟨hf, by simpa using hk⟩
  · exact .inr ⟨hf, by omega, by omega, by simpa using hk⟩
theorem calls_of_budget {t : Tree S Q R α} {q h} (u : Budget a o j t q 0 h) (ψ) : Law.Calls o (t.shadow ψ) h := by
  induction t generalizing h ψ with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) ψ
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r) ψ⟩
  | act m op k ih => exact fun i _ => ih i (u.2 i) _
  | layer l f k ih =>
    rcases u with u | u
    · exact lawCalls_mono (lawCalls_bind (calls_every fun x => reads_calls (u.1 x)) fun v => ih u.2 _) (by simp)
    · exact absurd u.2.2.1 (by omega)
end Budgets

abbrev asking : Asked P G → Bool := (· matches .prove ..)
abbrev oracle' : Asked P G → Bool := fun c => !(c matches .prove ..)
abbrev wide : Chk P G → Bool := fun c => !(c matches .inl (.prove ..))
/-- A mark that charges x for a check, y for a hash and z for a request. -/
structure Charges (o : Chk P G → Bool) (x y z : ℕ) : Prop where
  (x1 : x ≤ 1) (y1 : y ≤ 1) (check : ∀ s, (o (.inr s)).toNat ≤ x) (hash : ∀ c, (o (.inl (.hash c))).toNat ≤ y)
  (other : ∀ c, o (.inl (.other c)) = false) (prove : ∀ s u, (o (.inl (.prove s u))).toNat ≤ z)
variable {o : Chk P G → Bool} {x y z : ℕ} (C : Charges o x y z)
include C
theorem reads_probe (L) (c : Asked P G) : Reads wide o (probe (RG := RG) L c) (x * (hashing c).toNat) := by
  unfold probe
  rcases e : early L c with _ | s
  · trivial
  · have : hashing c = true := by cases c <;> first | rfl | cases e
    exact ⟨rfl, by simpa [this] using C.check s, fun _ => trivial⟩
theorem calls_guard (c : Asked P G) (L) : Law.Calls o (guard (RG := RG) c L) (y * (hashing c).toNat + (x + z) * (asking c).toNat) := by
  cases c with
  | other c => exact ⟨by simp [C.other], fun _ => trivial⟩
  | hash c => exact ⟨by simpa [hashing] using C.hash c, fun _ => trivial⟩
  | prove s u =>
    refine lawCalls_mono (lawCalls_bind (Hop.calls_call _ (C.check s)) (b := z) fun r => ?_) (by simp [hashing])
    split; exacts [⟨C.prove s u, fun _ => trivial⟩, trivial]
theorem reads_routine {f : Prog (Asked P G) (Told P RG) β} {j} (hf : Law.Plain oracle' f j) (L) (e : β × List P.St → α) :
    Reads wide o (e <$> f.serve guard L) (y * j) := by
  induction f generalizing j with
  | ret => trivial
  | draw => exact hf.elim
  | ask c k ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := hf.2.1; omega⟩
    have more (r) : Reads wide o (e <$> (k r).serve guard L) (y * j) := ih r (hf.2.2 r)
    cases c with
    | other c => exact ⟨rfl, by simp [C.other], fun r => reads_mono (more r) (by simp [C.other, Nat.mul_succ])⟩
    | hash c =>
      have := C.hash c
      exact ⟨rfl, this.trans (by rw [Nat.mul_succ]; omega), fun r => reads_mono (more r) (by rw [Nat.mul_succ]; omega)⟩
    | prove => cases hf.1
theorem reads_flag (L) (f : Prog (Asked P G) (Told P RG) S.V) : Reads wide o (flag L f) x := by
  cases f with
  | ask c k => exact reads_mono (reads_bind (k := 0) (reads_probe C L c) fun _ => trivial) (by cases hashing c <;> simp)
  | _ => trivial
variable {t : Tree S (Asked P G) (Told P RG) α} {q d h n : ℕ}
theorem budget_spying (ht : t.Caps hashing (Law.Plain oracle' · 1) q d h) (hn : Law.Calls asking t.skel n) (L) :
    Budget wide o 1 (spying t L) ((2 * x + y) * q) ((2 * x + y) * d) ((x + y) * h + (x + z) * n) := by
  induction t generalizing q d h n L with
  | ret => trivial
  | draw ω k ih => exact fun b hb => ih b (ht b hb) (hn b hb) L
  | ask c k ih =>
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le ht.1; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn.1
    refine budget_mono (budget_after (reads_calls (reads_probe C L c)) (h := y * (hashing c).toNat + (x + z) * (asking c).toNat +
      ((x + y) * h + (x + z) * n)) fun b => ?_) le_rfl le_rfl (le_of_eq (by ring))
    split
    · trivial
    · exact budget_after (calls_guard C c L) fun r => ih r.1 (by simpa using ht.2 r.1) (by simpa using hn.2 r.1) _
  | act m op k ih => exact ⟨Unrolled.widen_keeps _ ht.1, fun i => ih i (ht.2 i) (hn i (PMF.mem_support_uniformOfFintype i)) L⟩
  | layer l f k ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht.2.1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.2.2.1
    refine budget_mono (budget_layer C.x1 (fun _ => reads_flag C ..) (q := x * l.card + (y * l.card + (2 * x + y) * q))
      (d := x + (y + (2 * x + y) * d)) ⟨test_keeps .., fun i => budget_layer C.x1 (fun _ => reads_flag C ..) ?_⟩)
      (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl
    match i with
    | 0 => exact budget_layer C.y1 (fun v => by simpa using reads_routine C (ht.1 v) L _) (ih (by simpa using ht.2.2.2) hn L)
    | 1 => exact ⟨Unrolled.widen_keeps _ measure_keeps, fun _ => trivial⟩
    | 2 => trivial
theorem budget_extract (ht : t.Caps hashing (Law.Plain oracle' · 1) q d h) (hn : Law.Calls asking t.skel n) (b L i) :
    Budget wide o 1 (extract guard none' hashing b t L i) (y * q) (y * d) (y * h + (x + z) * n) := by
  induction t generalizing q d h n L i with
  | ret => trivial
  | draw ω k ih => exact fun b hb => ih b (ht b hb) (hn b hb) L i
  | ask c k ih =>
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le ht.1; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn.1
    rw [extract]
    split
    · trivial
    · rw [if_neg not_false]
      exact budget_mono (budget_after (calls_guard C c L) fun r => ih r.1 (by simpa using ht.2 r.1) (by simpa using hn.2 r.1) _ _)
        le_rfl le_rfl (le_of_eq (by ring))
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j) (hn j (PMF.mem_support_uniformOfFintype j)) L i⟩
  | layer l f k ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht.2.1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.2.2.1
    rw [extract]
    split
    · exact ⟨measure_keeps, fun _ => trivial⟩
    refine ⟨test_keeps .., fun j => ?_⟩
    match j with
    | 0 => exact budget_mono (budget_layer C.y1 (fun v => by simpa using reads_routine C (ht.1 v) L _)
        (ih (by simpa using ht.2.2.2) hn L _)) (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl
    | 1 => trivial
    | 2 => trivial
omit C
abbrev hashed' : Chk P G → Bool := Sum.elim hashing fun _ => false
abbrev asked' : Chk P G → Bool := (· matches .inl (.prove ..))
theorem onHashes : Charges (hashed' (P := P) (G := G)) 0 1 0 := ⟨by omega, le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => rfl, fun _ _ => le_rfl⟩
theorem onChecks : Charges (Sum.isRight : Chk P G → Bool) 1 0 0 := ⟨le_rfl, by omega, fun _ => le_rfl, fun _ => le_rfl, fun _ => rfl, fun _ _ => le_rfl⟩
theorem onAsks : Charges (asked' (P := P) (G := G)) 0 0 1 := ⟨by omega, by omega, fun _ => le_rfl, fun _ => le_rfl, fun _ => rfl, fun _ _ => le_rfl⟩
variable {A : Foe P RG} (hA : A.Meets hashing (Law.Plain oracle' · 1) q d h) (hn : Law.Calls asking (A.tree ()).skel n)
include hA hn
theorem spy_counts : Counted wide hashed' 1 q d h (spy A) ∧ Counted wide Sum.isRight 1 (2 * q) (2 * d) (h + n) (spy A) ∧
    Law.Calls asked' (spy A) n := by
  have m := (Unrolled.mass_beside unflag 0 A.start).trans hA.1
  exact ⟨counting.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ m (by simpa using budget_spying onHashes (hA.2 ()) hn []),
    counting.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ m (by simpa using budget_spying onChecks (hA.2 ()) hn []),
    calls_of_budget (by simpa using budget_spying onAsks (hA.2 ()) hn []) _⟩
theorem seeker_counts (b k) : Counted wide hashed' 1 q d h (seeker A b k) ∧ Law.Calls Sum.isRight (seeker A b k) n ∧
    Law.Calls asked' (seeker A b k) n :=
  ⟨counting.2.2.1 _ _ _ _ (.draw (unif (Fin (k - 1 + 1))) fun j => extract guard none' hashing b (A.tree ()) [] j) _ _ _ _ _ _ _ hA.1
      fun j _ => by simpa using budget_extract onHashes (hA.2 ()) hn b [] j,
    fun j _ => calls_of_budget (by simpa using budget_extract onChecks (hA.2 ()) hn b [] j) _,
    fun j _ => calls_of_budget (by simpa using budget_extract onAsks (hA.2 ()) hn b [] j) _⟩
omit hA hn
theorem finderCounts : FinderCounts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hn => ⟨spy_counts hA hn, seeker_counts hA hn⟩
end Vrf.Vole.Cipher
