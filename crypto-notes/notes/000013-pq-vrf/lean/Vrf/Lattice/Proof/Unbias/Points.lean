import Vrf.Lattice.Statement.Unique
import Vrf.Lattice.Proof.Bytes.Pack
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Math.OneHash
/-! # The points H(2, ·) name the key and the input -/
noncomputable section
namespace Vrf.Lattice.Unbias
open Classical Common Vrf.Core Vrf.Math Vrf.Math.OneHash
variable (P : Params)

/-- The points at which outputs for (pk, x) are read. -/
def Cell (y : Bytes × Input) (z : Bytes) : Prop := y.1.length = P.offset 7 ∧ ∃ d, z = hashIn P y.1 y.2 2 d
variable {P}
theorem hashIn_inj {pk pk' : Bytes} {x x' : Input} {a a' d d'} (l : pk.length = pk'.length)
    (e : hashIn P pk x a d = hashIn P pk' x' a' d') : (pk, x) = (pk', x') ∧ a = a' := by
  have e₁ := List.append_cancel_left e
  simp only [List.append_assoc] at e₁
  obtain ⟨rfl, e₂⟩ := List.append_inj e₁ l
  obtain ⟨n, e₃⟩ := List.append_inj e₂ (by simp [toLE])
  obtain ⟨e₄, f⟩ := List.append_inj e₃ (toLE_inj (by simpa using x.2) (by simpa using x'.2) n)
  exact ⟨by rw [Subtype.ext e₄], (List.cons.inj f).1⟩
theorem apart {y y' z} (c : Cell P y z) (c' : Cell P y' z) : y = y' :=
  let ⟨l, _, e⟩ := c; let ⟨l', _, e'⟩ := c'; (hashIn_inj (l.trans l'.symm) (e.symm.trans e')).1
/-- All points at which outputs are read. -/
abbrev Outer (P : Params) (z : Bytes) : Prop := ∃ y, Cell P y z
theorem avoids_xof {a : Fin 256} (h : a ≠ 3) (d) : Avoids (Outer P) (xof P a d) :=
  .call fun ⟨_, _, _, e⟩ => by simp [xofIn, hashIn, h] at e
theorem avoids_hash {pk : Bytes} (l : pk.length = P.offset 7) (x) {a : Fin 256} (h : a ≠ 2) (d) : Avoids (Outer P) (hash P pk x a d) :=
  .call fun ⟨_, l', _, e⟩ => h (hashIn_inj (l.trans l'.symm) e).2
theorem avoids_shared : Avoids (Outer P) (shared P) := .map _ (.each fun _ => avoids_xof (by decide) _)
theorem avoids_digits {pk : Bytes} (l : pk.length = P.offset 7) (x) : Avoids (Outer P) (trueDigits P pk x) :=
  avoids_shared.bind fun _ => (avoids_xof (by decide) _).bind fun _ => (avoids_hash l x (by decide) _).bind fun _ => trivial
theorem plain_shared : NoDraw (shared P) := Hop.noDraw_map _ (Hop.noDraw_each fun _ _ => trivial)
theorem plain_true (pk x) : NoDraw (trueOutput P pk x) := by
  unfold trueOutput; split_ifs
  exacts [Hop.noDraw_bind (Hop.noDraw_bind plain_shared fun _ _ _ => trivial) fun _ _ => trivial, trivial]
theorem plain_verify (pk x p) : NoDraw (verify P pk x p) := by
  unfold verify; dsimp only; split_ifs
  swap; · trivial
  refine Hop.noDraw_bind plain_shared fun _ => ?_
  split_ifs
  swap; · trivial
  refine Hop.noDraw_bind (fun _ => trivial) fun _ => Hop.noDraw_bind (fun _ => trivial) fun _ =>
    Hop.noDraw_bind (fun _ => trivial) fun _ => ?_
  split_ifs
  exacts [fun _ => trivial, trivial]
theorem output_law (h : 32 ≤ P.stream) : (unif P.Stream).map output = unif Output := by
  obtain ⟨e, -, o⟩ := Streams.Main.prefixes P.stream 32
  rw [← e]
  simp only [Streams.filled, PMF.map_comp, PMF.map_bind, Function.comp_def, (o P).1 h]
  exact (PMF.bind_const ..).trans (PMF.map_id _)
def named (h : 32 ≤ P.stream) (rule : Rule) :
    Named (S := (scheme P rule).toVerifier) (unif P.Stream) (unif Output) ⟨trueOutput P, plain_true⟩ where
  cell := Cell P
  ok pk := pk.length = P.offset 7
  apart _ _ _ := apart
  avoids pk x y n := by
    dsimp only [trueOutput]; split_ifs with l
    exacts [((avoids_digits l x).mono fun _ c => ⟨y, c⟩).bind fun d => .map _ (.map _ (.call fun c => n (apart ⟨l, d, rfl⟩ c))), trivial]
  fresh pk x := by
    dsimp only [trueOutput]; split_ifs with l
    · rw [← output_law h, PMF.map_comp]
      exact FreshOn.read ((avoids_digits l x).mono fun _ c => ⟨_, c⟩) (fun d => ⟨l, d, rfl⟩) _
    · exact fun _ _ => (PMF.map_const ..).symm
  plain := by exact plain_verify

/-! ## The verifier's last call -/
theorem verify_calls (pk x p) : Law.Calls (Outer P ·) (verify P pk x p) 1 := by
  have z {α : Type} {p : Hashing P α} (h : Avoids (Outer P) p) : Law.Calls (Outer P ·) p 0 := Avoids.calls (h.mono (by simp))
  unfold verify; dsimp only; split_ifs with ok
  swap; · trivial
  refine Hop.calls_add (m := 1) (z avoids_shared) fun _ => ?_
  split_ifs
  swap; · trivial
  refine Hop.calls_add (m := 1) (z (avoids_xof (by decide) _)) fun _ =>
    Hop.calls_add (m := 1) (z (avoids_hash ok.1.1 _ (by decide) _)) fun _ => Hop.calls_add (m := 1) (z (avoids_hash ok.1.1 _ (by decide) _)) fun _ => ?_
  split_ifs
  exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, trivial]
theorem verify_meets (g : Bytes → P.Stream) (pk x p) (T : Set Output) :
    Meets g (fun z => Cell P (pk, x) z ∧ output (g z) ∈ T) (verify P pk x p >>= fun v => pure (∃ y ∈ v, y ∈ T)) := by
  unfold verify; dsimp only; split_ifs with ok
  swap; · exact .no (by simp)
  rw [LawfulMonad.bind_assoc]
  refine .bind _ fun _ => ?_
  split_ifs
  swap; · exact .no (by simp)
  simp only [LawfulMonad.bind_assoc]
  refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
  split_ifs
  exacts [.call fun h => ⟨⟨ok.1.1, _, rfl⟩, by simpa using h⟩, .no (by simp)]
end Vrf.Lattice.Unbias
