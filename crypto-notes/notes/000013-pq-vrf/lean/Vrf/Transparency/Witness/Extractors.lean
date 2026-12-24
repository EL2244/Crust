import Vrf.Transparency.Statement.Directory
import Vrf.Transparency.Statement.Running
import Vrf.Transparency.Statement.Bytes.Claims
/-! # Pins: extractors and guesses read keys from strings that were hashed, and from nothing else -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Vole Vrf.Math Transparency.Lists
/-- Pin: the wrapper reads a witness from the extracted or guessed string alone, and its simulator sends pads. -/
theorem wrapper_reads {F : Whole} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
    (U : L.Use Wit) : U.system = (wrap F L).system U.outer ∧ U.outer.proj = U.read ∧ U.outer.secret = id ∧ U.outer.rel = U.rel ∧
    (∀ s a b c d x, U.outer.read s a b c d x = U.read (x ∘ .inr)) ∧ (∀ s, U.outer.fake s = pure L.blank) ∧
    (∀ s m, U.outer.fits s m) ∧ ∀ e : Writes F L, U.running e = ((wrap F L).running e).system
      (wholeFaker F.G (wrap F L).z F.tree F.cap (Vole.running (S := (wrap F L).S) L.rel _ e) e rfl _ _) U.outer False F.t :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ => rfl⟩
/-- Pin: a job reads each key from its own part of the string, and the directory joins the jobs. -/
theorem job_reads (F : Whole) {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1))
    {rel : S → Key × Key → Prop} (J : I → Job C rel) (j : Job C rel) :
    let u := (j.live F).use ((j.live F).faithful e) j.π
    (∀ x, u.read x = some (j.π.join fun i => C.key fun a => x (.inl (i, a)))) ∧
    j.piece F e = ⟨_, _, _, _, Pt.law, u.rel, u.system, (j.claim ·.1), (j.turn ·.1), (j.iff ·.1)⟩ ∧
    directory F e J = joined (fun i => (J i).piece F e) ∧ directoryLaw F e J = joinedLaw fun i => (J i).piece F e :=
  ⟨fun _ => rfl, rfl, rfl, rfl⟩
/-- Pin: the joined system puts what a part extracts or guesses back in order, and does no more. -/
theorem joined_reads {S W I : Type} {rel : S → W → Prop} (A : I → Piece rel) :
    joined A = (System.pi fun o => (orIdle A o).Γ).comap (toParts A) id (fun s k => (turnAt A s).symm k.2) ∧
    (∀ s w, (toParts A).fro s w = (turnAt A s).symm w.2) ∧ (∀ x, (toParts A).back x = some ((orIdle A x.1).claim x.2)) ∧
    (∀ s, turnAt A s = (orIdle A (place A s).1).turn (place A s).2) ∧ (∀ i, orIdle A (some i) = A i) ∧
    (∀ u z, (orIdle A none).Γ.guess u z = []) ∧ (∀ l s π, (orIdle A none).Γ.extract l s π = none) ∧
    ∀ z, joinedLaw A z = (orIdle A z.1).law z.2 :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
open Bytes in
/-- Pin: the same on bytes. The extractor tries the strings that the queries give, and a guess is read from a hash of a label. -/
theorem bytes_reads (cap h D t c) : let Γ := system (cap := cap) h D t c; let A (s : Bool × Claim) := job (cap := cap) h D s.1 s.2
    (∀ Q s b, Γ.extract Q s b = ((A s).F.decode b).bind fun π => (((A s).F.fresh.candidates ((A s).F.faker c) Q (A s).s { π with }).map
      fun y => ⟨_, (A s).read (y.2 ∘ .inr)⟩).find? (Bytes.rel s)) ∧
    (∀ l z, Γ.guess l z = (List.flatMap (fun y => y.2.elim [] fun m =>
      (((A y.1).F.faker c).guess m.σ m.π m.note z).map fun x => (y.1, ⟨_, (A y.1).read x⟩)) l).take t) ∧
    (∀ l z, Γ.set l z = List.findSome? (fun y => y.2.bind fun m => ((A y.1).F.faker c).install m.plan m.h z) l) ∧ Γ.secret = id ∧
    (∀ long p x, (A (long, .key p)).read x = (Task.keys (Bytes.keys long) x (), Task.keys (Bytes.keys long) x ())) ∧
    (∀ long p l x, (A (long, .labels p l)).read x = (Task.keys (Bytes.keys long) x (), Task.keys (Bytes.keys long) x ())) ∧
    (∀ long p p' l x, (A (long, .rotation p p' l)).read x =
      (Task.keys (Bytes.keys long) x (!p.odd), Task.keys (Bytes.keys long) x p.odd)) ∧
    ∀ long s w, (sizeHom long).fro s w = (pick long w).getD (0, 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
open Bytes Gadget in
/-- Pin: what one query gives: a guess at the string, or the seed of a leaf with the sent commitment. -/
theorem query_reads {cap : ℕ} {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L) (c : ℕ) :
    (∀ σ π l y, (F.faker c).guess σ π l y = match y.1 with
      | .label σ' e x => if h : σ' = σ ∧ ∃ k, prodNo k = e then [bits F.at' x + l h.2.choose] else []
      | _ => []) ∧
    (∀ Q σ i j a, (F.faker c).seed Q σ i j a = Q.findSome? fun y =>
      let t := val (fun _ => y.2) (F.fresh.leaf σ i j 0)
      if h : ∃ s : Word 128, y.1 = .leaf σ (leafNode i (index j)) s ∧ t.1 = a then some (h.choose, t) else none) ∧
    (F.faker c).note = Ops.labels _ :=
  ⟨fun _ _ _ ⟨y, _⟩ => by cases y <;> rfl, fun _ _ _ _ _ => rfl, rfl⟩
end Vrf.Transparency.Witness
