import PerfectCorrectness.Oracle.Attacks
import Shared.Cryptography.OneWay.Transcripts
import Shared.Cryptography.PublicKey.Transcripts

/-! # An oracle that hides nothing has no key agreement that never fails -/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Filter Oracle

variable {O : Oracle}

/-- In a protocol that never fails, the transcript determines the key. Given two runs with one transcript, Alice's secret
from either of them fits Bob's secret from the second. -/
theorem key_eq_of_view_eq {A B M K : Type} {P : Protocol A B M K} (perfect : P.error = 0) {a a' b b'}
    (ha : a ∈ P.secretA.support) (ha' : a' ∈ P.secretA.support) (hb' : b' ∈ P.secretB.support)
    (same : P.view a b = P.view a' b') : P.keyA a (P.transcript a b) = P.keyA a' (P.transcript a' b') := by
  obtain ⟨_, _, rectangle⟩ := P.exists_view_rectangle (P.view a' b')
  have mixed : P.view a b' = P.view a' b' := (rectangle a b').2 ⟨((rectangle a b).1 same).1, ((rectangle a' b').1 rfl).2⟩
  have first := not_not.1 (never_of_ex_pr_nonpos perfect.le ha hb')
  have second := not_not.1 (never_of_ex_pr_nonpos perfect.le ha' hb')
  simp only [P.transcript_eq_ofFn_view, same, mixed] at first second ⊢
  exact first.trans second.symm

/-- Given both secrets, the conversation can be replayed in polynomial time. -/
theorem computes_transcript {a b m : ℕ → ℕ} {P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2}
    (length : O.Computes enc m) (messages : PolyTimeWith O fun n => (P n).messages)
    (sayA : O.Efficient fun n => Function.uncurry (P n).sayA) (sayB : O.Efficient fun n => Function.uncurry (P n).sayB) :
    O.Efficient fun n => Function.uncurry (P n).transcript := by
  have step {γ : Type} {e : γ → Tree} {p : γ → Σ n, Str (a n) × Str (b n)} {t : ∀ c, List (Str (m (p c).1))} (hp : PTime e p)
      (ht : PTime e t) : O.Computes e fun c => t c ++ [(P (p c).1).next (p c).2.1 (p c).2.2 (t c)] := by
    have hn : O.Computes e fun c => (p c).1 := .of_ptime (PTree.fst hp)
    have secrets : PTime e fun c => (p c).2 := PTree.snd hp
    have choice {e : γ → Tree} {x y : ∀ c, Str (m (p c).1)} (ht : PTime e t) (hx : PTime e x) (hy : PTime e y) :
      PTime e fun c => t c ++ [if (t c).length % 2 = 0 then x c else y c] := by ptime
    exact ((Computes.of_ptime ht).pair ((Oracle.Efficient.call sayA hn (.of_ptime (secrets.fst.pair ht))).pair
      (Oracle.Efficient.call sayB hn (.of_ptime (secrets.snd.pair ht))))).post fun _ h => choice h.fst h.snd.fst h.snd.snd
  let e (p : Σ n, Str (a n) × Str (b n)) : Tree := enc (p, (P p.1).messages)
  have count : PTime e fun p => (P p.1).messages := PTree.self.snd
  have short : Bounded enc fun n => Str (m n) := bounded_of_computes length <| by
    have : PTime (fun n => enc (m n)) m := PTree.self
    ptime
  obtain ⟨size, poly, small⟩ := SmallIf.length_le count.pbound (short.pull (e' := e) Sigma.fst PTree.self.fst.fst)
  have input : PTime e fun p => p := PTree.self.fst
  have round := step (e := ext (ext e fun _ => ℕ) fun q => List (Str (m q.1.1))) input.weaken.weaken PTime.var
  have loop := OTime.recurrence_of_small (e := e) (O := fun _ => O) (σ := fun p => (P p.1).history p.2.1 p.2.2)
    (fun p _ t => t ++ [(P p.1).next p.2.1 p.2.2 t]) (fun _ _ _ => rfl) count (PTime.nil.congr fun _ => rfl) round poly
    fun p i hi => small p _ (by simpa using hi)
  have hn : PTime (ext enc fun n => Str (a n) × Str (b n)) fun p => p.1 := PTree.self.fst
  exact Computes.efficient (OTime.andThen (Computes.call messages (.of_ptime hn)) loop)

/-- A circuit finds the key from the transcript, and so tells it from a random bit. -/
theorem HidesNothing.no_perfect_keyAgreement (h : HidesNothing O) : ¬O.HasPerfectKeyAgreement := by
  rintro ⟨a, b, m, P, secretA, secretB, messages, sayA, sayB, keyA, -, perfect, secure⟩
  obtain ⟨coinsA, drawA, fewA, timeA, possibleA, reachesA⟩ := secretA.exists_sampler
  obtain ⟨coinsB, drawB, fewB, timeB, possibleB, reachesB⟩ := secretB.exists_sampler
  have self : O.Computes enc fun n : ℕ => n := .of_ptime .self
  have length : O.Computes enc m :=
    (Oracle.Efficient.call sayA self ((timeA self (.const (0 : Str 0))).pair (.of_ptime .nil))).length
  have game : IsGame O fun n _ r => ((P n).view (drawA n r.2.1) (drawB n r.2.2),
      (P n).keyA (drawA n r.2.1) ((P n).transcript (drawA n r.2.1) (drawB n r.2.2))) := .mk fun hn hr =>
    have alice := timeA hn hr.snd.fst
    have transcript :=
      Oracle.Efficient.call (computes_transcript length messages sayA sayB) hn (alice.pair (timeB hn hr.snd.snd))
    .pair (transcript.post fun _ h => ptime_of_ofFn (h.congr fun _ => Protocol.ofFn_view ..))
      (Oracle.Efficient.call keyA hn (alice.pair transcript))
  have attack := h.exists_circuit game ((self.call messages).pair length) (fun e h => by
      have hμ : PTime e fun n => (P n).messages := h.fst
      have hm : PTime e m := h.snd
      exact ⟨by ptime, by ptime⟩)
    (perfect.mono fun n perfect _ r r' => key_eq_of_view_eq perfect (possibleA ..) (possibleA ..) (possibleB ..))
  obtain ⟨k, ⟨c, often⟩, longA, longB⟩ := (attack.and ((eventually_le_pow fewA).and (eventually_le_pow fewB))).exists
  obtain ⟨n, ⟨D, circuit, reads⟩, longA, longB, S, large, ε, small, secure⟩ :=
    (often.and_eventually (longA.and (longB.and (eventually_resists secure (k := fun n => n ^ c + 1) (by ptime))))).exists
  -- The test "the key is not the one that `D` finds" accepts no real key, and half of the random ones.
  have advantage := secure (fun y => D y.1 - y.2)
    (((circuit.comp_proj (by fun_prop)).op (· - ·) (IsProj.with (s := 0) (by fun_prop))).mono large)
  have real : ((P n).session.pr fun y => D y.1 - y.2 = 1) = 0 := by
    simp only [Law.pr_eq_zero_iff, Protocol.session, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := reachesA n _ longA x hx
    obtain ⟨r', rfl⟩ := reachesB n _ longB y hy
    exact (sub_eq_zero.2 (reads (0, r, r'))).trans_ne zero_ne_one
  have half (d : F2) : ((unif F2).pr fun x => d - x = 1) = 1 / 2 :=
    (Law.pr_congr _ (by revert d; decide : ∀ x, d - x = 1 ↔ x = d - 1)).trans ((pr_unif_eq _).trans (by simp))
  simp only [real, Law.pr_prod, half, Law.ex_const] at advantage
  linarith [(abs_le.1 advantage).1]

end PerfectCorrectness.Separation
