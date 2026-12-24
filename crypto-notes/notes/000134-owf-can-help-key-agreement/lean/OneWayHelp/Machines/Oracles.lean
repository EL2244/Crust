import OneWayHelp.Definitions.Reductions
import OneWayHelp.Machines.Tactic
import Shared.Complexity.Classes.Oracle

/-!
# From the rules to `BlackBox`, and back

A machine *offers* an object if it can answer the queries to it. In these terms `BlackBox F` says that whatever offers
`x` also offers `F x`. So a proof of efficiency never mentions a machine: it assumes that the ingredients are offered,
and follows the program.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {α α' Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {e' : α' → Tree} {O : α → Q → A}

/-- Given the code `e a` and the oracle `O a`, one machine answers the queries to `x a` in polynomial time. -/
def Offers (e : α → Tree) {Ω : α → Type} [∀ a, Oracle (Ω a)] (x : ∀ a, Ω a) (O : α → Q → A) : Prop :=
  OTime (ext e fun a => Query (Ω a)) (fun p => ask (x p.1) p.2) fun p => O p.1

/-- The machine flips coins, and then offers an object whose law is `μ a`. -/
def OffersRandom (e : α → Tree) {Ω : α → Type} [∀ a, Oracle (Ω a)] (μ : ∀ a, Law (Ω a)) (O : α → Q → A) : Prop :=
  ∃ (r : α → ℕ) (g : ∀ a, Str (r a) → Ω a),
    PTime e r ∧ (Offers (ext e fun a => Str (r a)) (fun p => g p.1 p.2) fun p => O p.1) ∧ ∀ a, μ a = law (g a)

/-- The code of an element of a sum is a constant tag and the code of the element. -/
theorem ptree_tagged {t : Tree} {g : α → Tree} (h : PTree e g) : PTree e fun a => .node t (g a) :=
  (PTree.const t).node h

theorem oTime_sumMap {X X' Y Y' : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (X' a)] [∀ a, Coded (Y a)]
    [∀ a, Coded (Y' a)] (f : ∀ a, X a → Y a) (g : ∀ a, X' a → Y' a)
    (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1)
    (hg : OTime (ext e X') (fun p => g p.1 p.2) fun p => O p.1) :
    OTime (ext e fun a => X a ⊕ X' a) (fun p => Sum.map (f p.1) (g p.1) p.2) fun p => O p.1 :=
  (oTime_sumElim (e := ext e fun a => X a ⊕ X' a) (O := fun p => O p.1) (Y := fun p => Y p.1 ⊕ Y' p.1)
    (f := fun p x => .inl (f p.1 x)) (g := fun p x => .inr (g p.1 x)) PTime.var
    (OTree.comp (hf.pull (fun q : Σ p : Σ a, X a ⊕ X' a, X p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map X))
      (ptree_tagged .self).oTree)
    (OTree.comp (hg.pull (fun q : Σ p : Σ a, X a ⊕ X' a, X' p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map X'))
      (ptree_tagged .self).oTree)).congr fun ⟨_, s⟩ => by cases s <;> rfl

namespace Offers
variable {Ω Ω' ι : α → Type} [∀ a, Oracle (Ω a)] [∀ a, Oracle (Ω' a)] [∀ a, Coded (ι a)] {x : ∀ a, Ω a}
  {Θ : ∀ a, ι a → Type} [∀ a i, Oracle (Θ a i)]

theorem congr {y : ∀ a, Ω a} (h : Offers e x O) (eq : ∀ a, y a = x a) : Offers e y O := (funext eq : y = x) ▸ h

theorem pull (h : Offers e x O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Offers e' (fun a => x (φ a)) fun a => O (φ a) :=
  OTime.pull h (fun p : Σ a, Query (Ω (φ a)) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => Query (Ω a))

theorem weaken (h : Offers e x O) (ι : α → Type) [∀ a, Coded (ι a)] :
    Offers (ext e ι) (fun p => x p.1) fun p => O p.1 :=
  h.pull Sigma.fst ptree_ext

/-- One query. -/
theorem call (h : Offers e x O) (q : ∀ a, Query (Ω a)) (hq : PTime e q) : OTime e (fun a => ask (x a) (q a)) O :=
  oTime_call (f := fun a => ask (x a)) h hq

theorem fst {x : ∀ a, Ω a × Ω' a} (h : Offers e x O) : Offers e (fun a => (x a).1) O :=
  (oTree_snd ((h.weaken fun a => Query (Ω a)).call (fun p => Sum.inl p.2) (ptree_tagged PTree.self.snd)) :)

theorem snd {x : ∀ a, Ω a × Ω' a} (h : Offers e x O) : Offers e (fun a => (x a).2) O :=
  (oTree_snd ((h.weaken fun a => Query (Ω' a)).call (fun p => Sum.inr p.2) (ptree_tagged PTree.self.snd)) :)

theorem pair {y : ∀ a, Ω' a} (hx : Offers e x O) (hy : Offers e y O) : Offers e (fun a => (x a, y a)) O :=
  oTime_sumMap (fun a => ask (x a)) (fun a => ask (y a)) hx hy

/-- Every member of a family. -/
theorem each {x : ∀ a i, Θ a i} (h : Offers e x O) : Offers (ext e ι) (fun p => x p.1 p.2) fun p => O p.1 :=
  (oTree_snd (((h.weaken ι).weaken fun p => Query (Θ p.1 p.2)).call (fun q => Sigma.mk q.1.2 q.2)
    (PTree.self.fst.snd.node PTree.self.snd)) :)

/-- One member of a family. -/
theorem apply {x : ∀ a i, Θ a i} {i : ∀ a, ι a} (h : Offers e x O) (hi : PTime e i) : Offers e (fun a => x a (i a)) O :=
  h.each.pull (fun a => ⟨a, i a⟩) hi.ptree_ext

/-- A family is offered if its members are. -/
theorem family {x : ∀ a i, Θ a i} (h : Offers (ext e ι) (fun p => x p.1 p.2) fun p => O p.1) : Offers e x O :=
  ((OTree.keep (OTime.pull h (fun p : Σ a, Σ i, Query (Θ a i) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
    (ptree_ext_sigma (δ := fun a i => Query (Θ a i))))).comp (PTree.self.fst.snd.fst.node PTree.self.snd).oTree :)

end Offers

/-! ## Running a given machine -/

/-- An oracle machine can be run with any oracle that we can compute. -/
theorem oTime_run {X Y Q' A' : Type} [Coded X] [Coded Y] [Coded Q'] [Coded A'] {M : OracleAlgorithm X Q' A' Y}
    (hM : M.IsPolyTime) {x : α → X} {O' : α → Q' → A'} (hx : PTime e x)
    (hO : OTime (ext e fun _ => Q') (fun p => O' p.1 p.2) fun p => O p.1) :
    OTime e (fun a => M.run (O' a) (x a)) O := by
  obtain ⟨c, short⟩ := hM.short
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := fun a q => (enc (O' a q)).size) hO.size
    ((hx.size.add (.const 1)).pow c)
  have rounds := hM.rounds.call hx
  have small (a : α) (i : ℕ) (hi : i ≤ M.rounds (x a)) : ∀ r ∈ M.answers (O' a) (x a) i, (enc r).size ≤ b a := by
    induction i with
    | zero => nofun
    | succ i ih =>
      refine List.forall_mem_append.2 ⟨ih (by omega), List.forall_mem_singleton.2 (le a _ ?_)⟩
      simpa only [codeLength_eq] using short (x a) _ ((M.length_answers (O' a) (x a) i).trans_lt hi)
  have step : OTime (ext (ext e fun _ => ℕ) fun _ => List A') (fun p => O' p.1.1 (M.query (x p.1.1) p.2))
      fun p => O p.1.1 :=
    hO.pull (fun p : Σ _ : Σ _ : α, ℕ, List A' => ⟨p.1.1, M.query (x p.1.1) p.2⟩)
      (PTree.self.fst.fst.node (hM.query.call (hx.weaken.weaken.pair PTime.var)))
  refine (OTime.recurrence_of_small (σ := fun a => M.answers (O' a) (x a))
    (fun a _ l => l ++ [O' a (M.query (x a) l)]) (fun _ _ _ => rfl) rounds PTime.nil
    (step.apply (fun p r => p.2 ++ [r]) (PTime.var.weaken.append (PTime.var.cons .nil)))
    ((rounds.pbound.mul (hb.add (.const 1))).add (.const 1)) fun a i hi => ?_).apply (fun a l => M.output (x a) l)
    (hM.output.call (hx.weaken.pair PTime.var))
  exact (size_enc_list_le (small a i hi)).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by simpa using hi)))

variable {Ω Ω' ι : Type} [Oracle Ω] [Oracle Ω'] [Coded ι] {Θ : ι → Type} [∀ i, Oracle (Θ i)]

/-- Whatever offers `x` offers `F x`. -/
theorem BlackBox.offers {F : Ω → Ω'} (h : BlackBox F) {x : α → Ω} (hx : Offers e x O) :
    Offers e (fun a => F (x a)) O :=
  let ⟨_, hM, eq⟩ := h
  (oTime_run (e := ext e fun _ => Query Ω') (O := fun p => O p.1) (O' := fun p => ask (x p.1)) hM PTime.var
    (hx.weaken fun _ => Query Ω')).congr fun p => (congrFun (eq (x p.1)) p.2).symm

theorem BlackBoxPPT.offersRandom {S : Ω → ∀ i, Law (Θ i)} (h : BlackBoxPPT S) {x : α → Ω} {i : α → ι}
    (hx : Offers e x O) (hi : PTime e i) : OffersRandom e (fun a => S (x a) (i a)) O :=
  let ⟨coins, F, hcoins, hF, eq⟩ := h
  ⟨fun a => coins (i a), fun a => F (x a) (i a), hcoins.call hi, ((hF.offers hx).apply hi).each, fun _ => eq ..⟩

/-! ## Making a machine -/

/-- Machines can use oracles of type `Ω`: they can recognize a query, and the answers have polynomial length once they
have been cut by `cut`. This is the identity except for an eavesdropper, whose guess at a key may be very long. -/
structure ShortAnswers (Ω : Type) [Oracle Ω] (cut : Answer Ω → Answer Ω) : Prop where
  nonempty : Nonempty (Query Ω)
  query : Recognized (enc : Unit → Tree) fun _ => Query Ω
  cut_time : PolyTime cut
  short : PSize (fun p : Ω × Query Ω => enc p.2) fun p => cut (ask p.1 p.2)

/-- Machines can stand in for oracles of type `∀ i, Θ i`: they can recognize an answer. -/
structure Presentable (Θ : ι → Type) [∀ i, Oracle (Θ i)] : Prop where
  nonempty : Nonempty (Σ i, Answer (Θ i))
  index : Recognized (enc : Unit → Tree) fun _ => ι
  answer : Recognized enc fun i => Answer (Θ i)

namespace ShortAnswers
variable {cut : Answer Ω → Answer Ω}

/-- A machine offers its own oracle, with the answers cut. -/
theorem offers_cut (h : ShortAnswers Ω cut) (e : α → Tree) (x y : α → Ω) (eq : ∀ a q, ask (y a) q = cut (ask (x a) q)) :
    Offers e y fun a q => cut (ask (x a) q) :=
  (OTime.ask_of_short (e := ext e fun _ => Query Ω) (O := fun p q => cut (ask (x p.1) q)) PTime.var
    (PBound.pull h.short (fun p : Σ _ : α, Query Ω => (x p.1, p.2)) PTree.self.snd)).congr fun _ => eq ..

/-- A machine offers its own oracle. -/
theorem offers (h : ShortAnswers Ω fun r => r) (e : α → Tree) (x : α → Ω) : Offers e x fun a => ask (x a) :=
  h.offers_cut e x x fun _ _ => rfl

theorem prod {cut' : Answer Ω' → Answer Ω'} (h : ShortAnswers Ω cut) (h' : ShortAnswers Ω' cut') :
    ShortAnswers (Ω × Ω') (Sum.map cut cut') where
  nonempty := h.nonempty.map Sum.inl
  query := h.query.sum h'.query
  cut_time := ((PTime.sumElim (e := (enc : Answer Ω ⊕ Answer Ω' → Tree)) (ι := fun _ => Answer Ω ⊕ Answer Ω')
    (f := fun _ r => .inl (cut r)) (g := fun _ r => .inr (cut' r)) PTime.self (h.cut_time.call PTime.var).inl
    (h'.cut_time.call PTime.var).inr).congr (g := Sum.map cut cut') fun s => by cases s <;> rfl).polyTime
  short := by
    obtain ⟨c, hc⟩ := h.short
    obtain ⟨d, hd⟩ := h'.short
    refine ((((PBound.size.add (.const 1)).pow c).add ((PBound.size.add (.const 1)).pow d)).add (.const 4)).of_le ?_
    rintro ⟨x, q | q⟩
    · have := (hc (x.1, q)).trans (Nat.pow_le_pow_left (by omega : (enc q).size + 1 ≤ 1 + (enc q).size + 1 + 1) c)
      change 1 + (enc (cut (ask x.1 q))).size + 1 ≤ (1 + (enc q).size + 1 + 1) ^ c + _ + 4
      dsimp only at this
      generalize (_ + 1) ^ d = m
      omega
    · have := (hd (x.2, q)).trans (Nat.pow_le_pow_left (by omega : (enc q).size + 1 ≤ 3 + (enc q).size + 1 + 1) d)
      change 3 + (enc (cut' (ask x.2 q))).size + 1 ≤ _ + (3 + (enc q).size + 1 + 1) ^ d + 4
      dsimp only at this
      generalize (_ + 1) ^ c = m
      omega

theorem prod_id (h : ShortAnswers Ω fun r => r) (h' : ShortAnswers Ω' fun r => r) :
    ShortAnswers (Ω × Ω') fun r => r :=
  (congrArg (ShortAnswers (Ω × Ω')) (funext fun r => by cases r <;> rfl)).mp (h.prod h')

/-- The machine behind a proof by the rules. -/
theorem exists_algorithm {X Y : Type} [Coded X] [Coded Y] (h : ShortAnswers Ω cut) {f : Ω → X → Y} (y₀ : Y)
    (hY : Recognized (enc : Unit → Tree) fun _ => Y)
    (hf : OTime (fun p : Ω × X => enc p.2) (fun p => f p.1 p.2) fun p q => cut (ask p.1 q)) :
    ∃ M : OracleAlgorithm X (Query Ω) (Answer Ω) Y, M.IsPolyTime ∧ ∀ O, M.run (ask O) = f O := by
  obtain ⟨q₀⟩ := h.nonempty
  obtain ⟨M, hM, run, -⟩ := OTime.exists_algorithm_of_short (x := Prod.snd) hf q₀ y₀
    (PBound.pull h.short (fun p : Ω × X => (p.1, q₀)) (.const (enc q₀))) h.query hY
  have input : PTime (enc : X × List (Answer Ω) → Tree) fun p => (p.1, p.2.map cut) :=
    PTime.self.fst.pair (PTime.map (f := fun _ => cut) PTime.self.snd (h.cut_time.call PTime.var))
  let M' : OracleAlgorithm X (Query Ω) (Answer Ω) Y :=
    ⟨M.rounds, fun x l => M.query x (l.map cut), fun x l => M.output x (l.map cut)⟩
  have same (O : Ω) (x : X) (k : ℕ) : (M'.answers (ask O) x k).map cut = M.answers (fun q => cut (ask O q)) x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [OracleAlgorithm.answers, List.map_append, ← ih]; rfl
  exact ⟨M', ⟨hM.rounds, (hM.query.call input).polyTime, (hM.output.call input).polyTime,
    hM.short.imp fun c short x l lt => short x _ ((List.length_map _).trans_lt lt)⟩,
    fun O => funext fun x => (congrArg (M.output x) (same O x _)).trans (run (O, x))⟩

/-- **A construction is black-box if it can be offered.** -/
theorem blackBox (h : ShortAnswers Ω cut) (hΘ : Presentable Θ) {F : Ω → ∀ i, Θ i}
    (hF : Offers (fun p : Ω × ι => enc p.2) (fun p => F p.1 p.2) fun p q => cut (ask p.1 q)) : BlackBox F :=
  h.exists_algorithm (X := Σ i, Query (Θ i)) (Y := Σ i, Answer (Θ i)) (f := fun O q => ⟨q.1, ask (F O q.1) q.2⟩)
    hΘ.nonempty.some (hΘ.index.sigma (hΘ.answer.pull (fun p : Σ _ : Unit, ι => p.2) PTree.self.snd))
    ((OTree.keep (OTime.pull (e' := fun p : Ω × Σ i, Query (Θ i) => enc p.2) hF (fun p => ⟨(p.1, p.2.1), p.2.2⟩)
      .self)).comp (PTree.self.fst.fst.node PTree.self.snd).oTree :)

/-- The same for a randomized machine. -/
theorem blackBoxPPT (h : ShortAnswers Ω cut) (hΘ : Presentable Θ) {S : Ω → ∀ i, Law (Θ i)}
    (hS : OffersRandom (fun p : Ω × ι => enc p.2) (fun p => S p.1 p.2) fun p q => cut (ask p.1 q)) :
    BlackBoxPPT S := by
  obtain ⟨r, g, hr, hg, eq⟩ := hS
  obtain ⟨c, le⟩ := hr.pbound
  obtain ⟨N, hN, le'⟩ := (((PBound.size (e := (enc : ι → Tree))).add (.const 1)).pow c).exists_ptime
  have fits (p : Ω × ι) : r p ≤ N p.2 := (le p).trans (le' p.2)
  have coins : PTime (ext (fun p : Ω × ι => enc p.2) fun p => Str (N p.2))
      fun q (i : Fin (r q.1)) => q.2 (Fin.castLE (fits q.1) i) := by ptime
  refine ⟨N, fun O i ρ => g (O, i) fun j => ρ (Fin.castLE (fits (O, i)) j), hN.polyTime, h.blackBox ?_ (.family ?_),
    fun O i => (eq (O, i)).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm⟩
  · exact ⟨hΘ.nonempty.map fun p => ⟨p.1, Sigma.mk 0 p.2⟩, hΘ.index,
      Recognized.sigma (β := fun i => Str (N i)) (δ := fun i _ => Answer (Θ i)) (by ptime)
        (hΘ.answer.pull Sigma.fst ptree_ext)⟩
  · exact hg.pull (fun q : Σ p : Ω × ι, Str (N p.2) => ⟨q.1, fun i => q.2 (Fin.castLE (fits q.1) i)⟩)
      (ptree_ext.node coins)

end ShortAnswers
end OneWayHelp
