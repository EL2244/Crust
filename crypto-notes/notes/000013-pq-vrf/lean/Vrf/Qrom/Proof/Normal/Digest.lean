import Vrf.Qrom.Statement.Digest
import Vrf.Qrom.Proof.Normal.OuterTop
import Vrf.Qrom.Proof.Normal.Lifts
import Vrf.Core.Main
import Vrf.Math.Forced
/-! # Honest keys under names with a digest -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind bind_assoc
open scoped ENNReal
variable {Q G D J Y En α β σ τ : Type} {R : Q → Type} {RG : G → Type}

theorem fixed_abs (g : (x : G) → RG x) {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)} (ψ : σ → τ)
    (e : ∀ x s, fixed g (h' x (ψ s)) = (fixed g (h x s)).map fun r => (r.1, ψ r.2)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h' (ψ s)) = (fixed g (p.serve h s)).map fun r => (r.1, ψ r.2) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [serve_pure, fixed_pure, PMF.pure_map]
  | hs _ d k ih => simp only [serve_seq, serve_sample, bind_map_left, fixed_seq, ih, PMF.map_bind]
  | hc x k ih => simp only [serve_seq, serve_call, fixed_seq, e, PMF.bind_map, comp_def, ih, PMF.map_bind]
variable {S : System Q R} (digest : S.Pub → Prog Q R D)
theorem game_digest (win : S.Goal α) (B : (published S digest).Player α) :
    ((published S digest).game fun a s => win a (s.1.1, s.2)).run B () = (S.game win).run (digesting digest B) () := by
  simp only [Code.run, System.game, bind_map_left, bind_assoc, digesting, serve_seq, left, serve_via, serve_call, System.host]
  refine bind_congr fun y => ?_
  rw [serve_still fun x => call x, via_self, bind_map_left]
  refine bind_congr fun d => ?_
  rw [← serve_abs (h := (published S digest).host) (h' := S.host) (fun s => (s.1.1, s.2)) ?_ _ ((y.1, d), y.2, []), bind_map_left]
  rintro (x | e | a | p) s <;> exact Functor.map_map ..
theorem bare_digest (B : (published S digest).Player Prop) :
    (published S digest).bare.run B () = S.bare.run (digesting digest B) () := by
  simp only [Code.run, System.bare, bind_map_left, bind_assoc, digesting, serve_seq, left, serve_via, serve_call]
  refine bind_congr fun y => ?_
  rw [serve_still fun x => call x, via_self, bind_map_left]
  refine bind_congr fun d => ?_
  have := serve_abs (h := (published S digest).bare.host) (h' := S.bare.host) (fun s => (s.1.1, s.2))
    (by rintro (x | e | a | p) s <;> exact Functor.map_map ..) (B (y.1, d)) ((y.1, d), y.2)
  refine .trans ?_ (congrArg (· >>= fun r : Prop × S.bare.σ => pure r.1) this)
  exact (bind_map_left (fun r : Prop × (S.Pub × D) × S.σ => (r.1, r.2.1.1, r.2.2)) _ fun r => pure r.1).symm
theorem glue {Q' P L : Type} {R' : Q' → Type} (u : (x : Q') → Prog G RG (R' x)) (start : Prog Q' R' (P × τ)) (f : P × τ → Prog Q' R' (D × τ)) (l : L)
    (K : (P × D) × τ × L → Prog G RG β) (K' : P × τ × L → Prog G RG β)
    (h : ∀ k t, K' (k, t, l) = (fun r => (r.1, r.2, l)) <$> (f (k, t)).via u >>= fun r => K ((k, r.1), r.2)) :
    (fun y => (y.1, y.2, l)) <$> (start >>= fun y => (fun r => ((y.1, r.1), r.2)) <$> f y).via u >>= K =
      (fun y => (y.1, y.2, l)) <$> start.via u >>= K' := by
  simp only [via_bind, via_map, bind_map_left, bind_assoc, h]
theorem glue' {Q' P L : Type} {R' : Q' → Type} (u : (x : Q') → Prog G RG (R' x)) (start : Prog Q' R' ((P × D) × τ)) (l : L)
    (K : P × τ × L → Prog G RG β) : (fun y => (y.1, y.2, l)) <$> ((fun y => (y.1.1, y.2)) <$> start).via u >>= K =
      (fun y => (y.1, y.2, l)) <$> start.via u >>= fun y => K (y.1.1, y.2) := by
  simp only [via_map, bind_map_left]
theorem under_digest (M : S.Sim) (l) (p : S.Reads M.V α) : (publishing digest M).under l p = M.under l p :=
  congrArg (Prog.via · p) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
theorem host_digest (M : S.Sim) (η : S.Entry → PMF S.Out) : ((publishing digest M).game η).host = (M.game η).host := by
  funext c s; rcases c with x | e | a | p
  exacts [congrArg (_ <$> ·) (under_digest digest M ..), congrArg (· >>= _) (under_digest digest M ..),
    (congrArg (· >>= _) (under_digest digest M ..)).trans (bind_congr fun b => congrArg (· >>= _) (under_digest digest M ..)),
    congrArg (_ <$> ·) (under_digest digest M ..)]
theorem ideal_digest (M : S.Sim) (η : S.Entry → PMF S.Out) (B : (published S digest).Player Prop) :
    ((publishing digest M).game η).run B () = (M.game η).run (digesting digest B) () := by
  have ν : ((publishing digest M).game η).ν = (M.game η).ν := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [Layer.run, Layer.run, host_digest, ν]
  refine congrArg (aside (M.game η).ν) ?_
  have f : ((publishing digest M).game η).first () = (fun y => (y.1, y.2, [])) <$> M.under [] (publishing digest M).start :=
    congrArg (_ <$> ·) (under_digest digest M [] _)
  rw [f]
  have e (k) (t : M.τ) : (left (digest k)).serve (M.game η).host (t, []) =
      (fun r => (r.1, r.2, [])) <$> M.under [] ((digest k).serve M.oracle t) := by
    refine (serve_via ..).trans (.trans ?_ (congrArg (_ <$> ·) (via_serve ..)).symm)
    exact (serve_abs (fun t : M.τ => (t, ([] : List (S.Act × Bool)))) (fun x s => (serve_call (h := (M.game η).host) (.inl x) (s, [])).symm) _ t).symm
  refine glue _ M.start (fun y => (digest y.1).serve M.oracle y.2) [] _ _ fun k t => ?_
  exact (congrArg (· >>= _) (serve_seq ..)).trans ((bind_assoc ..).trans (congrArg (· >>= _) (e k t)))
theorem digests : Digests := fun Q D R S digest E => by
  refine ⟨fun M η => ⟨fun B => ?_, fun k h => ?_⟩, fun W => ⟨fun any B => ?_, fun B => ?_, fun m h => ⟨fun k => h.1 k.1, fun k => h.2 k.1⟩⟩,
    fun α A o ok q d h n c u => ?_⟩
  · rw [System.Sim.delta, System.real, bare_digest, ideal_digest]; rfl
  · rw [System.Sim.Still, host_digest]; rintro (x | e | a | p) s m <;> exact h _ s m
  · refine .trans ?_ (congrArg E.Pr (game_digest (S := probed W any) digest (guesses W any) B))
    refine congrArg E.Pr ?_
    simp only [Code.run, System.game, bind_map_left, map_bind, bind_assoc, Functor.map_map]
    have u : System.acts (S := probed (W.published digest) any) = System.acts (S := probed W any) := funext fun l => congrArg (List.filterMap · l)
      (funext fun | ⟨.output _, _⟩ => rfl | ⟨.act _, _⟩ => rfl | ⟨.peek _, _⟩ => rfl)
    congr! 6
    · funext c s; rcases c with x | e | a | (p | e) | g <;> rfl
    · simp only [guesses, System.Fresh, u]; rfl
  · refine .trans ?_ (congrArg E.Pr (game_digest (S := (probed W false).guessing) digest (foretold W) B))
    refine congrArg E.Pr ?_
    simp only [Code.run, System.game, bind_map_left, map_bind, bind_assoc, Functor.map_map]
    have u : System.acts (S := (probed (W.published digest) false).guessing) = System.acts (S := (probed W false).guessing) := funext fun l => congrArg (List.filterMap · l)
      (funext fun | ⟨.output _, _⟩ => rfl | ⟨.act (.inl _), _⟩ => rfl | ⟨.act (.inr _), _⟩ => rfl | ⟨.peek _, _⟩ => rfl)
    congr! 6
    · funext c s; rcases c with x | e | (a | a) | (p | e) | g <;> rfl
    · refine congrArg (anyOf _) (funext ?_)
      rintro (_ | ⟨⟨e | (a | g) | p, r⟩, l⟩) <;> first | rfl | (simp only [System.Fresh, u]; rfl)
  · have := Quantum.Lifting.around _ _ _ _ _ _ _ A (fun k => (fun d => ((k, d), ())) <$> left (digest k)) (fun a _ => pure a) o ok q d h n 0 c
      (fun k => Forced.calls_map _ _ _ _ ((((sides _ _ _ _ _ E).2.2.2 o n).1 _).2 (u k))) fun _ _ => trivial
    exact ⟨this.1, fun k => by have := this.2 k; simp only [bind_map_left, bind_pure] at this; exact this⟩
variable (cell : En → S.Entry) {name : S.Pub × D → En → J} {code : S.Pub → En → Prog Q R J}
theorem output_named (hn : Names digest name code) (g : (c : Q ⊕ J × S.Out) → Hash R (J × S.Out) Y c) (k e s) :
    fixed g ((hashed (published S digest) Y cell name).output (k, Hop.eval (fun x => g (.inl x)) (digest k)) e s) =
      fixed g ((S.hashed Y cell code).output k e s) := by
  simp only [outer, fixed_seq]
  congr 1; funext o; cases o
  · rfl
  · simp only [Option.elim, fixed_seq, fixed_left, hn.2, fixed_map, Hop.fixed_eval _ (hn.1 k), fixed_pure, PMF.pure_map, PMF.pure_bind]
variable (name code) in
theorem under_kept (M : (hashed (published S digest) Y cell name).Sim) (l) (p : (S.hashed Y cell code).Reads M.V α) :
    (keeping digest cell name code M).under l p = M.under l p :=
  congrArg (Prog.via · p) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
variable (name code) in
theorem host_kept (M : (hashed (published S digest) Y cell name).Sim) (ν : En → PMF Y) :
    ((keeping digest cell name code M).game ν).host = (M.game ν).host := by
  funext c s; have u {α} := under_kept (α := α) digest cell name code M; rcases c with x | e | a | p
  exacts [congrArg (_ <$> ·) (u ..), congrArg (· >>= _) (u ..), (congrArg (· >>= _) (u ..)).trans (bind_congr fun b => congrArg (· >>= _) (u ..)),
    congrArg (_ <$> ·) (u ..)]
theorem publishes : Publishes := fun Q J D Y En R S digest cell name code μ E ν hn hE => by
  have hW : Tabled (world E (J × S.Out) μ) all := tabled_beside hE _
  have st (g : (c : Q ⊕ J × S.Out) → Hash R (J × S.Out) Y c) : fixed g (hashed (published S digest) Y cell name).start =
      (fixed g (S.hashed Y cell code).start).map fun y => ((y.1, Hop.eval (fun x => g (.inl x)) (digest y.1)), y.2) := by
    simp only [fixed_left, fixed_seq, fixed_map, Hop.fixed_eval _ (hn.1 _), PMF.pure_map]; rfl
  have pr {p p' : Prog _ (Hash R (J × S.Out) Y) Prop} (h : ∀ g, fixed g p = fixed g p') : (world E _ μ).Pr p = (world E _ μ).Pr p' :=
    congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hW h)
  refine ⟨fun M A => ?_, fun A => ?_, fun M k h => ?_⟩
  rotate_right
  · rw [System.Sim.Still, host_kept]; rintro (x | e | a | p) s m <;> exact h _ s m
  · have a : (S.hashed Y cell code).real (world E _ μ) A = (hashed (published S digest) Y cell name).real (world E _ μ) fun k => A k.1 := by
      refine pr fun g => ?_
      simp only [Code.run, System.bare, bind_map_left, fixed_seq, st, PMF.bind_map, comp_def]
      congr 1; funext y
      have := fixed_abs g (h := (S.hashed Y cell code).bare.host) (h' := (hashed (published S digest) Y cell name).bare.host)
        (fun y => ((y.1, Hop.eval (fun x => g (.inl x)) (digest y.1)), y.2)) (by
          rintro (x | e | a | p) s <;> simp only [System.bare, fixed_map, PMF.map_comp, comp_def, output_named digest cell hn]) (A y.1) y
      erw [this, PMF.bind_map]; rfl
    have b : ((keeping digest cell name code M).game ν).run A () = (M.game ν).run (fun k => A k.1) () := by
      have n : ((keeping digest cell name code M).game ν).ν = (M.game ν).ν := funext fun | .inl _ => rfl | .inr _ => rfl
      have f : ((keeping digest cell name code M).game ν).first () =
          (fun y => (y.1, y.2, [])) <$> M.under [] (keeping digest cell name code M).start := congrArg (_ <$> ·) (under_kept digest cell name code M [] _)
      rw [Layer.run, Layer.run, host_kept, n, f]
      refine congrArg (aside (M.game ν).ν) ?_
      exact glue' _ M.start [] _
    rw [System.Sim.delta, System.Sim.delta, a, b]
  · have a (b) : (world E _ μ).Pr (((S.hashed Y cell code).test ν b).run A ()) =
        (world E _ μ).Pr (((hashed (published S digest) Y cell name).test ν b).run (fun k => A k.1) ()) := by
      refine pr fun g => ?_
      simp only [Code.run, System.test, bind_map_left, fixed_seq, st, PMF.bind_map, comp_def]
      congr 1; funext y
      have := fixed_abs g (h := (S.hashed Y cell code).tested ν b) (h' := (hashed (published S digest) Y cell name).tested ν b)
        (fun y => (((y.1.1, Hop.eval (fun x => g (.inl x)) (digest y.1.1)), y.1.2), y.2)) (by
          rintro (x | (e | a | p) | e) s
          any_goals simp only [System.tested, System.host, fixed_map, PMF.map_comp, comp_def, output_named digest cell hn]
          simp only [System.tested, fixed_seq, output_named digest cell hn, PMF.map_bind]
          congr 1; funext u
          split_ifs
          exacts [by simp only [fixed_pure, PMF.pure_map], by simp only [fixed_map, PMF.map_comp, comp_def]]) (A y.1) ((y.1, y.2, []), ∅, fun _ => none)
      have u : System.acts (S := hashed (published S digest) Y cell name) = System.acts (S := S.hashed Y cell code) := funext fun l => congrArg (List.filterMap · l)
        (funext fun | ⟨.output _, _⟩ => rfl | ⟨.act _, _⟩ => rfl | ⟨.peek _, _⟩ => rfl)
      erw [this, PMF.bind_map]; simp only [System.Fresh, u]; rfl
    rw [System.pseudorandom, System.pseudorandom, a, a]
theorem digestPseudorandom : DigestPseudorandom := fun Q J D Y En R S digest cell name code μ M η k E ε A j q d h hn hM hE hε sp c => by
  have a := pseudorandom Q J Y En R (published S digest) cell name μ (publishing digest M) η k (((digests _ _ _ S digest E).1 M η).2 k hM)
  have m : (hashed (published S digest) Y cell name).mark = (S.hashed Y cell code).mark := by funext c; rcases c with _ | _ | _ | _ <;> rfl
  refine ⟨(publishes _ _ _ _ _ _ S digest cell name code μ E _ hn hE).2.2 _ _ a.1, ((publishes _ _ _ _ _ _ S digest cell name code μ E _ hn hE).1 _ A).trans_le ?_⟩
  have b := a.2 E ε (fun k => A k.1) j q d h hE hε sp fun i => by rw [m]; exact c i.1
  rw [((digests _ _ _ S digest E).1 M η).1, clash, ideal_digest] at b
  exact b
theorem digestCases : DigestCases := fun Q D R S U H hH => by
  refine ⟨⟨fun k => ?_, fun g k e => ?_⟩, fun Y => (hashedSystems _ _ Y _).1 S _ U⟩
  · suffices ∀ n (k : Fin n → S.PK), NoDraw (each n fun i => H (k i)) from this _ k
    intro n k
    induction n with
    | zero => trivial
    | succ n ih => exact Hop.noDraw_bind (hH _) fun _ => Hop.noDraw_map _ (ih fun i => k i.succ)
  · simp only [fixed_map, fixed_each, Hop.fixed_eval _ (hH _), ← Subgaussian.pi_eq_each, Subgaussian.pi_pure, PMF.pure_map]
theorem lateByLifts : LateByLifts := fun Q J Y N R S code μ m χ q d h A c => by
  have := (Quantum.Lifting.lift _ _ _ _ _ _ _ _ A (toClaimsBy code μ χ) _ all q d h 0 fun _ =>
    mine_zero (toClaimsBy code μ χ) _ _ ?_ (fun _ _ => trivial) _ _ _).1 1 c ?_
  · refine ⟨(enters _ _ _ _ A _ 1 q d h c).1 () _ _ (fun _ u => u) ?_, by have := this.1; rwa [one_mul, zero_add] at this, this.2 ()⟩
    rintro ((x | z) | x) u <;> first | rfl | cases u
  · rintro (x | x) s u
    · exact (u rfl).elim
    · cases s; exacts [fun _ _ => trivial, trivial]
  · rintro ((x | z) | x) s u <;> first | exact (Bool.false_ne_true u).elim | (refine ⟨_, ?_, rfl⟩; exact ⟨rfl, one_pos, fun _ => trivial⟩)
end Vrf.Qrom.Normal
