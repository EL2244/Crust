import Vrf.Ring.Statement.SharedAscon
import Vrf.Ring.Proof.SharedCounts
import Vrf.Ring.Proof.SharedForge
import Vrf.Ring.Proof.SharedBlinds
import Vrf.Ring.Proof.SharedUnique
import Vrf.Ring.Proof.BesideCounts
import Vrf.Ring.Proof.AnyKeyCounts
/-! # Budgets in the shared games -/
noncomputable section
namespace Vrf.Ring.Scheme.Listed
open Common Classical Vrf.Ideal Vrf.Nizk
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} {L : S.Listed} [Fintype K] [Nonempty K] {U : ℕ}
  {o : W.Z → Bool} {a h q n r t c : ℕ}
theorem Plays.blank {A : ((L.vrf Y).system U false).Player α} (f : L.Plays A o a h q n) : L.Plays A (fun _ => false) 0 h q n :=
  ⟨fun _ => (Prog.Calls.none _ 0).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id, f.hash, f.out, f.asks⟩
variable [Fintype Y] [Nonempty Y]
theorem Owns.owner {A} (f : L.Owns (Y := Y) A o a h q n) (hc : ∀ l, ∀ g ∈ L.ring l, (S.T.keys g).length ≤ c) :
    (L.toOwner A).Fits o a h q 0 n c :=
  have b := (playedCounts W K X M V Y S L 0 _ 0 0 0 0 0 0 h q 0 n c S.costs_blank fun _ _ => .none _ _).1 A hc f.short
    ((Prog.Calls.none _ 0).of_le fun x => by rcases x with (_ | _) | _ <;> exact id) f.hash f.out
  ⟨Prog.Calls.map (calls_via (fun x => by rcases x with (z | z) | a <;> exact .call _) f.world), b.hash, b.out, b.shows, b.proofs⟩
variable (hr : ∀ g, (S.T.root g).prog.Calls o r) (ht : ∀ l v, (L.path l v).prog.Calls o t)
include hr ht
theorem Plays.values {A : ((L.vrf Y).system U false).Player α} (f : L.Plays A o a h q n) :
    (L.toValues A).Fits o (a + n * (r + t)) h n n :=
  have k pk := L.relay_all hr ht pk ((f.world pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id)
    ((f.hash pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id) (f.out pk) (f.asks pk)
  ⟨fun pk => calls_aside _ (k pk).1, fun pk => calls_aside _ (k pk).2.1, fun pk => calls_aside _ (k pk).2.2.1,
    fun pk => calls_aside _ (k pk).2.2.2.1⟩
theorem Plays.forger {A} (f : L.Plays (Y := Y) (U := U) A o a h q n) (d) : (L.toForger d A).Fits o (a + n * (r + t)) h n n (q + n) :=
  (sharedCounts W K X M V Y S L U o r t a h q n d hr ht).2.1 A fun pk =>
    ⟨(f.world pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id,
      (f.hash pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id, f.out pk, f.asks pk⟩
theorem Plays.framer {A} (f : L.Plays (Y := Y) (U := U) A o a h q n) (d) : (L.toFramer d A).Fits o (a + n * (r + t) + r) h n n (q + n) :=
  (sharedCounts W K X M V Y S L U o r t a h q n d hr ht).2.2 A fun pk =>
    ⟨(f.world pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id,
      (f.hash pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id, f.out pk, f.asks pk⟩
omit hr ht
theorem Plays.played {A : ((L.vrf Y).system U false).Player α} (p : L.Plays A o a h q n) {f i w} (c : S.Costs o f i w r)
    (ht : ∀ l v, (L.path l v).prog.Calls o t) : (L.played A).Calls o (U * f + a + n * (r + 2 * f + t + i + w)) :=
  L.played_calls c ht p.world p.asks fun _ => rfl
/-- A gap needs a failure of the proof system. -/
theorem Plays.gap_le [Fintype X] [Fintype V] [Nonempty V] {A} (f : L.Plays (Y := Y) (U := U) A o a h q n)
    (ring : ∀ pk, Leaves (fun c => (L.ring c.2.1).isSome) (A pk)) {j np nv ns ε} (l : S.Γ.Lawful j np nv ns) (e : S.Γ.Complete S.ν ε) :
    ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).gaps A ≤ ε (h + np * n) := by
  obtain ⟨ω, -⟩ := W.μ.support_nonempty
  have pk : Fin U → V := fun _ => Classical.arbitrary _
  obtain ⟨u, -⟩ := (S.hashes Y).start.support_nonempty
  obtain ⟨x, hx⟩ := (lawWith (S.hashes Y).answer ((A pk).serve ((L.vrf Y).system U false).host
    (pk, fun _ => Classical.arbitrary K, [])) u).support_nonempty
  obtain ⟨g, -⟩ := Option.isSome_iff_exists.1 (lawWith_leaves (leaves_serve (ring pk) _ _) _ x hx)
  let d : S.Request U := (x.1.1.1, (S.T.root g).val ω, (L.path [] (pk x.1.1.1)).val ω, x.1.1.2.2.1, x.1.1.2.2.2.1)
  have fit := (playedCounts W K X M V Y S L U _ 0 0 0 0 0 0 h q n 0 0 S.costs_blank fun _ _ => .none _ _).2.2.2 d A _
    (f.blank.values (r := 0) (t := 0) (fun _ => .none _ _) fun _ _ => .none _ _)
  exact (sharedCorrect W K X M V Y S L U d A ring).trans
    (e _ _ W.env _ _ (gapCounts W K X M V S U _ _ 0 0 0 0 0 j np nv ns _ h n n l fit).2.1)
end Vrf.Ring.Scheme.Listed
