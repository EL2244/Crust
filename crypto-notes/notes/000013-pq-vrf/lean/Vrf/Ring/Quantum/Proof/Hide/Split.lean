import Vrf.Ring.Quantum.Proof.Hide.Points
import Vrf.Ring.Proof.BlocksExact
import Vrf.Ring.Proof.Private
/-! # The code's random oracles, from a finite table of blocks and tables that may be fixed -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Setup Vrf.Math
open scoped ENNReal
section Sides
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}
theorem fixed_inline (g : Table R) (E' : Env Q' R') (p : Prog (Q ⊕ Q') (Two R R') α) :
    fixed g (Core.Proof.inline E' p) = E'.law (p.via (Math.fill g)) := by
  rw [Core.Proof.inline, fixed_seq, fixed_sample]
  refine congrArg _ (funext fun t => ?_)
  induction p generalizing t with
  | ret a => exact (PMF.pure_map Prod.fst (a, t)).symm
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | z
    · exact ih _ t
    · exact (congrArg (E'.answer z t).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
theorem gap_of_steady {E : Env Q R} (hE : Steady E) {p q : Prog Q R Prop} {c : ℝ}
    (h : ∀ g, |(Env.fixed g).Pr p - (Env.fixed g).Pr q| ≤ c) : |E.Pr p - E.Pr q| ≤ c := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> rw [sub_le_iff_le_add]
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (h g)).1).trans_eq (by rw [one_mul])
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (h g)).2).trans_eq (by rw [one_mul])
theorem steady_both {E : Env Q R} {E' : Env Q' R'} (hE : Steady E) (hE' : Steady E') : Steady (Core.beside E E') := fun ι _ p a c h => by
  simp only [Env.Pr, ← Core.Proof.law_inline]
  refine hE ι (fun i => Core.Proof.inline E' (p i)) a c fun g => ?_
  simp only [fixed_pr, fixed_inline]
  refine hE' ι (fun i => (p i).via (Math.fill g)) a c fun g' => ?_
  simpa only [fixed_pr, fixed_fill] using h (join g g')
/-- A bound at each table of the public oracles and the side world. -/
theorem at_side {G : Type} {RG : G → Type} (W : Ideal.World) {E : Env G RG} (hE : Quantum.Tabled E Qrom.all) (E₀ : Env Q R)
    {p q : Prog _ (Two (Two W.R RG) R) Prop} {c : ℝ} (h : ∀ g, |E₀.Pr (p.via (Math.fill g)) - E₀.Pr (q.via (Math.fill g))| ≤ c) :
    |(Core.beside (Core.beside W.env E) E₀).Pr p - (Core.beside (Core.beside W.env E) E₀).Pr q| ≤ c := by
  simp only [Env.Pr, ← Core.Proof.law_inline _ E₀]
  refine gap_of_steady (steady_both (steady_table W.μ W.g) (steady_of_tabled hE)) fun g => ?_
  simpa only [fixed_pr, fixed_inline, Env.Pr, Env.law_fixed] using h g
/-- Finitely many points are drawn whole. Some are read as they are, and all may move the answers at other points. -/
theorem split_part [∀ b, Countable (R b)] [∀ b, Countable (R' b)] (ν : (b : Q) → PMF (R b)) (ν' : (b : Q') → PMF (R' b)) (N K : Q → Prop)
    [Fintype {b // N b}] (m : ((b : {b // N b}) → R b) → (b : Q) → R b → R b) (hm : ∀ T b, (ν b).map (m T b) = ν b)
    {p q : Prog (Q ⊕ Q') (Two R R') Prop} {c : ℝ} (h : ∀ (t : Table R) (x : Table R'),
      let g (T : (b : {b // N b}) → R b) := join (fun b => if h : N b ∧ K b then T ⟨b, h.1⟩ else m T b (t b)) x
      |(mean (pi fun b : {b // N b} => ν b) fun T => mean (fixed (g T) p) ind).toReal -
        (mean (pi fun b : {b // N b} => ν b) fun T => mean (fixed (g T) q) ind).toReal| ≤ c) :
    |(Env.random (laws ν ν')).Pr p - (Env.random (laws ν ν')).Pr q| ≤ c := by
  let A := Two (Two R R') fun b : {b // N b} => R b
  let f : Q ⊕ Q' → (Q ⊕ Q') ⊕ {b // N b} | .inl b => if h : N b ∧ K b then .inr ⟨b, h.1⟩ else .inl (.inl b) | c => .inl c
  let e : ∀ c, A (f c) → Two R R' c
    | .inl b => fun v => if h : N b ∧ K b then cast (congrArg A (dif_pos h)) v else cast (congrArg A (dif_neg h)) v
    | .inr _ => id
  let m' (T) : ∀ c, Two R R' c → Two R R' c | .inl b => m T b | .inr _ => id
  let F (p : Prog _ (Two R R') Prop) : Prog _ (Two R R') Prop := sample (pi fun b : {b // N b} => ν b) >>= fun T =>
    (Private.fill T (p.via fun c => e c <$> call (f c))).via fun c => m' T c <$> call c
  have one (p) : (Env.random (laws ν ν')).Pr p = (Env.random (laws ν ν')).Pr (F p) := by
    rw [Env.Pr, ← law_relabel (ν' := laws (laws ν ν') fun b : {b // N b} => ν b) f (fun a b => ?_) e fun c => ?_, ← rom_random, rom_law,
      ← Env.Pr, Prog.Same.pr (Private.aside_whole _ _), Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq]
    · congr 3; funext T
      exact (law_relabel id injective_id (m' T) (fun c => by cases c; exacts [hm .., PMF.map_id _]) _).symm
    · rcases a with a | a <;> rcases b with b | b <;> simp only [f] <;> (try split_ifs) <;> simp
    · rcases c with b | b
      · have key (y) (a : f (.inl b) = y) : (laws (laws ν ν') (fun b : {b // N b} => ν b) (f (.inl b))).map (cast (congrArg A a)) =
            laws (laws ν ν') (fun b : {b // N b} => ν b) y := by subst a; exact PMF.map_id _
        by_cases h : N b ∧ K b
        · simp only [e, dif_pos h]; exact key _ (dif_pos h)
        · simp only [e, dif_neg h]; exact key _ (dif_neg h)
      · exact PMF.map_id _
  have : ∀ c, Countable (Two R R' c) := fun c => by cases c <;> infer_instance
  rw [one, one q]
  refine gap_of_steady (steady_random _) fun t => ?_
  have two (p) : (Env.fixed t).Pr (F p) = (mean (pi fun b : {b // N b} => ν b) fun T => mean (fixed (join
      (fun b => if h : N b ∧ K b then T ⟨b, h.1⟩ else m T b (t (.inl b))) fun b => t (.inr b)) p) ind).toReal := by
    rw [pr_fixed, fixed_seq, fixed_sample, mean_bind]
    congr 3; funext T
    rw [Math.fixed_via _ _ (fun c => m' T c (t c)) (fun _ => rfl), Private.fill,
      Math.fixed_via _ _ (join (fun c => m' T c (t c)) T) (fun c => by cases c <;> rfl), Math.fixed_via _ _ _ fun c => ?_]
    refine congrArg PMF.pure ?_
    rcases c with b | b
    · have key (y) (a : f (.inl b) = y) : cast (congrArg A a) (join (fun c => m' T c (t c)) T (f (.inl b))) =
          join (fun c => m' T c (t c)) T y := by subst a; rfl
      by_cases h : N b ∧ K b
      · simp only [e, join, dif_pos h]; exact key _ (dif_pos h)
      · simp only [e, join, dif_neg h]; exact key _ (dif_neg h)
    · rfl
  rw [two, two]; exact h ..
end Sides

variable {S : Setup} {ℓ : S.Lanes} {X M : Type}
attribute [local implicit_reducible] Setup.digests Setup.blocks
/-- A sum on salts. -/
def plus (a : S.z.Salt) : S.z.Salt ≃ S.z.Salt :=
  let e := Fintype.equivFin S.z.Salt; e.trans ((Equiv.addLeft (e a)).trans e.symm)
theorem plus_comm (a b : S.z.Salt) : plus a b = plus b a := congrArg (Fintype.equivFin S.z.Salt).symm (add_comm ..)
variable (ℓ X M) in
abbrev Blocked := Table (Hash.Read : S.Hash ℓ X M → Type)
/-- All blocks: the near ones from T, the others from `far`, and the salts from both. -/
def blockOf (far : Blocked ℓ X M) (T : Slate ℓ X M) : Blocked ℓ X M
  | .outer (.inl a) d => plus (far (.outer (.inl a) d)) (T (saltAt a d))
  | b => if h : near b then T ⟨b, h⟩ else far b
theorem blockOf_near (far : Blocked ℓ X M) (T) {b} (h : near b) (n : ¬ salted b) : blockOf far T b = T ⟨b, h⟩ := by
  rcases b with _ | ⟨_ | _, _⟩ | _ <;> first | exact dif_pos h | exact (n trivial).elim
/-- Hashed trees and challenges. -/
def hashedModel (far : Blocked ℓ X M) : Model ℓ X M where
  tab T y := Hash.read y (blockOf far T (Hash.home y))
  mix a d := plus (far (.outer (.inl a) d))
  salt _ _ _ := rfl
  plain T y h _ n := by
    rw [blockOf_near far T h fun c => n (by rcases y with _ | ⟨_ | _, _⟩ | ⟨y, _⟩ <;> first | exact c | cases y <;> exact c)]
  own T T' y c h := by
    rcases y with _ | _ | ⟨y, p⟩ <;> try exact c.elim
    refine congrArg (Hash.read _) ?_
    cases y <;> first | exact c.elim | exact dite_congr rfl h fun _ => rfl
variable (u : S.Outputs ℓ X M)
/-- The code's answers, from the blocks and the spare bits. -/
def codeOf (B : Blocked ℓ X M) (x : (b : S.Hash ℓ X M) → u.E b) (y : (S.blocks ℓ X M u).Call) : (S.blocks ℓ X M u).Ans y :=
  (u.split y.1).symm (B y.1, x y.1) y.2
theorem val_run (B x) (y : S.Hash ℓ X M) : Vole.val (codeOf u B x) ((S.blocks ℓ X M u).run y) = y.read (B y.home) := by
  simp only [Blocks.run, val_map, val_each, val_call, codeOf]
  exact congrArg (fun t : _ × _ => y.read t.1) (Equiv.apply_symm_apply ..)
/-- Each block is a point of its own. -/
@[reducible] def whole : Blocks (Hash.Read : S.Hash ℓ X M → Type) := { S.blocks ℓ X M u with home := id, model := call, read := fun _ => id }
theorem whole_exact : (whole u).Exact fun _ => unif _ :=
  ⟨fun _ _ => trivial, fun b => ⟨by show (decide (b ≠ b)).toNat ≤ 0; simp, fun _ => trivial⟩, fun _ => ⟨one_le_two, fun _ => trivial⟩, fun _ => PMF.bind_pure _, fun _ _ => rfl⟩
def unsalted (b : S.Hash ℓ X M) : Prop := ¬ salted b
/-- **A bound at all far blocks and spare bits** is a bound on the code's random oracles. -/
theorem split [Fintype (Spot ℓ X M)] {p q : Prog (S.blocks ℓ X M u).Call (S.blocks ℓ X M u).Ans Prop} {c : ℝ}
    (h : ∀ far x, |(mean (pi Spot.law) fun T => mean (fixed (codeOf u (blockOf far T) x) p) ind).toReal -
      (mean (pi Spot.law) fun T => mean (fixed (codeOf u (blockOf far T) x) q) ind).toReal| ≤ c) :
    |(Env.random fun y => unif ((S.blocks ℓ X M u).Ans y)).Pr p - (Env.random fun y => unif ((S.blocks ℓ X M u).Ans y)).Pr q| ≤ c := by
  rw [show (Env.random fun y => unif ((S.blocks ℓ X M u).Ans y)).Pr p = _ from Blocks.exact (whole_exact u) p,
    show (Env.random fun y => unif ((S.blocks ℓ X M u).Ans y)).Pr q = _ from Blocks.exact (whole_exact u) q]
  let m (T : Slate ℓ X M) : (b : S.Hash ℓ X M) → b.Read → b.Read | .outer (.inl a) d => plus (T (saltAt a d)) | _ => id
  have := u.finE
  refine split_part _ _ near unsalted m (fun T b => ?_) fun far x => ?_
  · rcases b with _ | ⟨_ | _, _⟩ | _ <;> first | exact unif_map_equiv _ | exact PMF.map_id _
  have e (T : Slate ℓ X M) : (fun b => if h : near b ∧ unsalted b then T ⟨b, h.1⟩ else m T b (far b)) = blockOf far T := funext fun b => by
    split
    · next h => exact (blockOf_near _ _ h.1 h.2).symm
    · next h => rcases b with _ | ⟨_ | _, _⟩ | _ <;> first | exact plus_comm .. | exact Eq.symm (dif_neg fun n => h ⟨n, id⟩)
  simp only [fun B (p : Prog _ _ Prop) => Math.fixed_via _ _ _ (Blocks.fixed_back (whole_exact u) B x) p]
  have := h far x
  simp only [← e] at this
  exact this
end Vrf.Ring.Hide
